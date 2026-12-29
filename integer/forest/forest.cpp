// Terra Mathematica, 29 December 2026. Extensive use of OpenAI's ChatGPT 6.3.
// Dyadic scan for the maximal-record and single-tree criteria. All comparisons
// use integers. The disjoint square sum is at most (2Y)^2 <= 2^60.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U = std::uint32_t;
using W = std::uint64_t;
struct Node { U v, t, p; };
struct Tree { U n, size, depth, least; };
void check(bool h) { if (!h) throw std::runtime_error("forest invariant failed"); }

struct Forest {
  std::vector<U> bits{0}, digits{1};
  std::vector<Node> stack;
  std::vector<bool> suppressed;
  U log3power(U p) {
    while (bits.size()<=p) {
      W carry=0;
      for (U& limb:digits) {
        const W x=3*W(limb)+carry;
        limb=U(x); carry=x>>32;
      }
      if (carry) digits.push_back(U(carry));
      U length=32*(digits.size()-1);
      for (U x=digits.back();x>1;x>>=1) ++length;
      bits.push_back(length);
    }
    return bits[p];
  }

  Tree walk(U n,U Y) {
    Tree r{n,0,0,n};
    stack.clear();
    stack.push_back({n,0,0});
    while (!stack.empty()) {
      const auto [v,t,p]=stack.back();
      stack.pop_back();
      check(v && v<=n);
      ++r.size;
      r.depth=std::max(r.depth,t);
      r.least=std::min(r.least,v);
      if (v>Y) {
        check(!suppressed[v-Y-1]);
        suppressed[v-Y-1]=true;
      }
      const U b=log3power(p);
      check(t<=b);
      if (t<b) stack.push_back({2*v,t+1,p});
      if (v%3==2) stack.push_back({(2*v-1)/3,t+1,p+1});
    }
    check(r.size<=n && r.depth<n);
    return r;
  }

  void octave(U a) {
    const U hi=U(1)<<a, Y=hi/2;
    suppressed.assign(Y,false);
    U count=0, deep=0;
    W population=0, pairs=0, deepPairs=0;
    Tree chosen{0,0,0,hi+1};
    // Larger endpoints first. By nesting, each suppressed endpoint is
    // already covered by its unique maximal ancestor.
    for (U n=hi; n>Y; --n) {
      if (suppressed[n-Y-1]) continue;
      const Tree r=walk(n,Y);
      ++count;
      population+=r.size;
      pairs+=W(r.size)*r.size;
      if (r.least<chosen.least) chosen=r;
      if ((n%27==17 || n%27==26) && r.depth>=3*a) {
        ++deep;
        deepPairs+=W(r.size)*r.size;
      }
    }
    check(population<=hi && population>=Y && chosen.n>Y && chosen.least<=Y+1);
    check(pairs<=W(hi)*hi);
    std::cout<<a<<','<<Y<<','<<count<<','<<population<<','<<pairs<<','<<deep<<','
      <<deepPairs<<','<<chosen.least<<','<<chosen.n<<','<<chosen.size<<','<<chosen.depth
      <<std::endl;
  }
};
int main(int argc,char** argv) {
  const int amax=argc>1 ? std::stoi(argv[1]):30;
  check(1<=amax && amax<=30);
  std::cout<<"a,Y,maximal,covered,pairs,deep,deep_pairs,pick_start,pick_root,pick_size,pick_depth\n";
  Forest f;
  for (int a=1; a<=amax; ++a) f.octave(a);
}

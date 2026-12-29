// Exact height-one counts and watch sieve for the shortcut Collatz map.
// Terra Mathematica, 29 December 2026. Extensive use of OpenAI's ChatGPT 6.3.
// Standard C++17. No network or floating-point tests.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint32_t;
using W = std::uint64_t;
void check(bool yes, const char* msg) { if (!yes) throw std::runtime_error(msg); }

// The two algorithms build separate exact comparison tables.
struct Powers {
  std::vector<U> bits{0};
  std::vector<U> last{1};  // little-endian base 2^32
  U log2pow3(U p) {
    while (bits.size() <= p) {
      W carry=0;
      for (U& limb:last) {
        const W y=W(limb)*3+carry;
        limb=U(y);
        carry=y>>32;
      }
      if (carry) last.push_back(U(carry));
      U j=32*(last.size()-1);
      for (U hi=last.back(); hi>1; hi>>=1) ++j;
      bits.push_back(j);
    }
    return bits[p];
  }
};
struct Entry {
  U M=0, age=0;
};
struct Node { U x,t,p; };
struct Reverse {
  Powers powers;
  std::vector<Node> stack;

  Entry visit(U n, U age_test) {
    stack.clear();
    stack.push_back({n,0,0});
    Entry ans;
    bool hit=false;
    while (!stack.empty()) {
      const auto [v,t,p] = stack.back();
      stack.pop_back();
      check(v>0 && v<=n, "invalid capped vertex");
      if (t==age_test) hit=true;
      ++ans.M;
      ans.age = std::max(ans.age,t);
      const U b = powers.log2pow3(p);
      check(t<=b, "invalid height");
      if (t<b) {
        stack.push_back({2*v,t+1,p});
      }
      if (v%3==2) stack.push_back({(2*v-1)/3,t+1,p+1});
    }
    check(hit==(ans.age>=age_test), "watch age discrepancy");
    check(ans.M<=n && ans.age<n, "a source repeated");
    return ans;
  }
};

// Independent forward sweep. The vector is indexed by the terminal root.
// Retain time zero, then a later time iff its gain exceeds all prior gains.
std::vector<Entry> forward(U N) {
  std::vector<Entry> a(N+1);
  std::vector<U> seen(N+1);
  Powers powers;
  for (U start=1;start<=N;++start) {
    U x=start,t=0,p=0,rt=0,rp=0;
    while (x<=N && seen[x]!=start) {
      seen[x]=start;
      if (t==0 || powers.log2pow3(p-rp)>=t-rt) {
        ++a[x].M; a[x].age=std::max(a[x].age,t);
        rt=t; rp=p;
      }
      ++t;
      if (x%2) { x=(3*x+1)/2; ++p; }
      else x /= 2;
    }
  }
  return a;
}
struct Max {
  U root=0, M=0, age=0;
  void update(U n, Entry e) {
    if (root==0 || W(M)*n<W(e.M)*root) {root=n; M=e.M; age=e.age;}
  }
  void print() const {
    if (!root) { std::cout << ",,,,"; return; }
    std::cout<<','<<root<<','<<M<<','<<age<<','<<static_cast<long double>(M)/root;
  }
};
int main(int argc, char** argv) {
  const int amax=argc>1 ? std::stoi(argv[1]):23;
  const int twice=argc>2 ? std::stoi(argv[2]):20;
  check(1<=twice && twice<=amax && amax<=30, "usage: height_one amax twice (1 <= twice <= amax <= 30)");
  auto fwd=forward(U(1)<<twice);
  Reverse rev;
  std::cout<<std::setprecision(12)<<std::fixed;
  std::cout<<"a,upper,pair,watch,watch17,watch26,all_M_sum,max_depth";
  for (std::string prefix : {"all","off"})
    for (std::string col : {"argmax","M","depth","M_over_n"})
      std::cout<<","<<prefix<<"_"<<col;
  std::cout<<'\n';
  for (int a=0;a<=amax;++a) {
    U hi=U(1)<<a, lo=hi/2, pair=0,w17=0,w26=0,maxage=0;
    W total=0;
    Max all,off;
    for (U n=lo+1;n<=hi;++n) {
      auto e=rev.visit(n,U(a));
      const U z=n%27;
      const bool special=z==17 || z==26;
      if (!special)
        check(e.M==1+(n%3==2?1u:0u)+(n%9==8?2u:0u),"outside residue formula");
      // Here a is exactly ceil(log2 n), including n=1.
      const bool watch=special && e.age>=U(a);
      if (n<fwd.size()) {
        check(e.M==fwd[n].M, "forward count");
        check(e.age==fwd[n].age, "forward maximum age");
      }
      pair+=special;
      w17+=watch && z==17;
      w26+=watch && z==26;
      total+=e.M;
      maxage=std::max(maxage,e.age);
      all.update(n,e);
      if (!watch) off.update(n,e);
    }
    std::cout<<a<<','<<hi<<','<<pair<<','<<(w17+w26)<<','<<w17<<','<<w26
             <<','<<total<<','<<maxage;
    all.print(); off.print();
    std::cout<<'\n'<<std::flush;
  }
  std::cerr<<"Exact forward vs inverse M and largest age agree for all roots 1.."
           <<(U(1)<<twice)<<".\nChecked outside residue formula for all applicable roots through "
           <<(U(1)<<amax)<<".\n";
}

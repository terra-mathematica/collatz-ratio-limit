// Independent extension of the height-one census by runs of inverse doublings.
// Terra Mathematica, 29 December 2026. Extensive use of OpenAI's ChatGPT 6.3.
// Standard C++17. Selection and comparisons use only exact integer operations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iomanip>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U=std::uint32_t;
using W=std::uint64_t;
void check(bool yes,const char* msg) { if (!yes) throw std::runtime_error(msg); }

// Incremental exact floor(log2(3^p)), using base 2^32.
struct Powers {
  std::vector<U> bits{0}, digits{1};
  U operator()(U p) {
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
};

// Counts and greatest record age at n. The three flags record an actual
// vertex of the corresponding depth. Maximal depth gives a second test.
struct Entry { U m=0, age=0; std::array<bool,3> hit{}; };
struct Node { U v,t,p; };
struct Gaps {
  Powers powers;
  std::vector<Node> stack;
  Entry visit(U n,const std::array<U,3>& thresholds) {
    stack.clear();
    stack.push_back({n,0,0});
    Entry ans;
    while (!stack.empty()) {
      const auto [v,t,p]=stack.back();
      stack.pop_back();
      const U b=powers(p);
      check(t<=b,"height violation");
      const U q=b-t;
      check(q<=30 && v && (W(v)<<q)<=n,"invalid run");
      ans.m+=q+1;
      ans.age=std::max(ans.age,b);
      for (int i=0;i<3;++i)
        if (t<=thresholds[i] && thresholds[i]<=b) ans.hit[i]=true;
      // A gap g corresponds to g-1 doublings, then one odd inverse.
      // Since 2 is -1 modulo 3, the admissible gap parity is fixed.
      switch (v%3) {
        case 0: break;
        case 1:
          for (U g=2;g<=q+1;g+=2) stack.push_back({((v<<g)-1)/3,t+g,p+1});
          break;
        case 2:
          for (U g=1;g<=q+1;g+=2) stack.push_back({((v<<g)-1)/3,t+g,p+1});
          break;
      }
    }
    for (int i=0;i<3;++i) check(ans.hit[i]==(ans.age>=thresholds[i]),"depth test");
    check(ans.m<=n && ans.age<n,"record bound");
    return ans;
  }
};

struct Max {
  U arg=0, m=0, age=0, ties=0;
  std::array<U,3> qualifying{};
  std::array<bool,3> first{};
  void update(U n,const Entry& e) {
    const W left=W(m)*n, right=W(e.m)*arg;
    if (!arg || left<right) {
      arg=n; m=e.m; age=e.age; ties=1;
      first=e.hit;
      for (int i=0;i<3;++i) qualifying[i]=e.hit[i];
    } else if (left==right) {
      ++ties;
      for (int i=0;i<3;++i) qualifying[i]+=e.hit[i];
    }
  }
  void print() const {
    check(arg!=0,"empty maximum");
    std::cout<<','<<arg<<','<<m<<','<<age<<','<<static_cast<long double>(m)/arg;
  }
};
struct Cut {
  U n17=0, n26=0;
  Max off;
  U count() const { return n17+n26; }
  void update(U n,U z,const Entry& e,int i) {
    if (!e.hit[i]) off.update(n,e);
    else if (z==17) ++n17;
    else if (z==26) ++n26;
    else check(false,"bad residue");
  }
  void print() const {std::cout<<','<<count()<<','<<n17<<','<<n26;}
};

int main(int argc,char** argv) {
  const int amax=argc>1 ? std::stoi(argv[1]):30;
  check(0<=amax && amax<=30,"usage: deep_sieve [maximum octave, 0 to 30]");
  std::ofstream deep_list;
  if (argc>2) {
    deep_list.open(argv[2]);
    check(deep_list.is_open(),"cannot open list file");
    deep_list<<"a,n,residue,M,depth\n";
  }
  std::cout<<std::setprecision(12)<<std::fixed;
  std::cout<<"a,upper,pair,watch,watch17,watch26,all_M_sum,max_depth";
  auto heading=[](const std::string& p) {
    for (std::string col:{"argmax","M","depth","M_over_n"}) std::cout<<','<<p<<'_'<<col;
  };
  heading("all"); heading("off");
  std::cout<<",all_ties";
  const std::string names[]={"candidate3","candidate13over2"};
  for (auto& s:names) {
    std::cout<<','<<s<<"_cut,"<<s<<','<<s<<"_17,"<<s<<"_26,all_argmax_in_"<<s
             <<",all_ties_in_"<<s;
    heading("off_"+s);
  }
  std::cout<<'\n';
  Gaps solver;
  for (U a=0;a<=U(amax);++a) {
    const U hi=U(1)<<a;
    const std::array<U,3> thresholds={a,3*a,(13*a+1)/2};
    U pair=0,maxage=0;
    W total=0;
    Max all;
    std::array<Cut,3> cuts{};
    for (U n=hi/2+1;n<=hi;++n) {
      auto e=solver.visit(n,thresholds);
      const U z=n%27;
      const bool special=z==17 || z==26;
      if (!special) {
        check(e.m==1+(n%3==2 ? 1u:0u)+(n%9==8 ? 2u:0u),"outside formula");
        e.hit.fill(false);
      }
      if (e.hit[2] && argc>2)
        deep_list<<a<<','<<n<<','<<z<<','<<e.m<<','<<e.age<<'\n';
      pair+=special;
      total+=e.m;
      maxage=std::max(maxage,e.age);
      all.update(n,e);
      for (int i=0;i<3;++i) cuts[i].update(n,z,e,i);
    }
    std::cout<<a<<','<<hi<<','<<pair;
    cuts[0].print();
    std::cout<<','<<total<<','<<maxage;
    all.print(); cuts[0].off.print();
    std::cout<<','<<all.ties;
    for (int i=1;i<3;++i) {
      check(cuts[i].count()<=cuts[i-1].count(),"nested counts");
      std::cout<<','<<thresholds[i];
      cuts[i].print();
      std::cout<<','<<all.first[i]<<','<<all.qualifying[i];
      cuts[i].off.print();
    }
    std::cout<<'\n'<<std::flush;
  }
  if (argc>2) { deep_list.close(); check(!deep_list.fail(),"list write failed"); }
  std::cerr<<"Exact gap runs completed through "<<(U(1)<<amax)<<" roots.\n";
}

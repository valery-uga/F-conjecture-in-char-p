// Independent audit of FP.Table.System.Tests for q=11 and q=13.
// Compile and run from lean:
//   c++ -O3 -std=c++17 table_loop.cpp -o /tmp/table_loop
//   /tmp/table_loop ../odd
// The data inputs are the two plain hexadecimal tables, no saved orbits
// or partitions. No result of this program is imported into Lean.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U = uint32_t;
using Count = uint64_t;
using namespace std;
using Clock = chrono::steady_clock;
static void require(bool ok, const string &s) { if (!ok) throw runtime_error(s); }
static int pop(U m) { return __builtin_popcount(m); }
static U low(U m) { return m & -m; }

struct Perm {
  array<array<U,128>,4> chunk{};
  template<class F> Perm(int n, F image) {
    U all=0;
    for (int i=0; i<n; ++i) {
      int j=image(i);
      require(0<=j && j<n && !(all&(1u<<j)), "invalid permutation");
      all|=1u<<j;
      for (int x=0; x<128; ++x)
        if(x & (1<<(i%7))) chunk[i/7][x]|=1u<<j;
    }
  }
  U operator()(U m) const {
    return chunk[0][m&127] | chunk[1][(m>>7)&127] |
           chunk[2][(m>>14)&127] | chunk[3][m>>21];
  }
};

struct Stats {
  Count total=0, tight=0;
  int minMargin=99999, maxMargin=-1;
  void add(int margin) {
    if (margin<0) throw runtime_error("negative margin: "+to_string(margin));
    ++total; tight+=(margin==0);
    minMargin=min(minMargin,margin); maxMargin=max(maxMargin,margin);
  }
};

struct Audit {
  const int q,n,k,M; const U full;
  vector<uint8_t> tab;
  vector<Perm> affine,step;
  vector<U> centers,leaders;
  Stats stats[4];
  Clock::time_point start=Clock::now();
  explicit Audit(int prime) : q(prime),n(2*(q+1)),k((q+1)/2),M(q==11?36:18),
      full((1u<<n)-1),tab(1u<<(n-1),255) {}
  void tick(string s) const {
    cerr<<"q="<<q<<" "<<s<<"  "<<chrono::duration<double>(Clock::now()-start).count()<<"s\n";
  }
  int pw(int x,int e) const {
    int r=1;
    for(int j=0;j<e;++j) r=r*x%q;
    return r;
  }
  // b=true is a positive block. Infinity has index q. Evaluate the
  // homogeneous forms directly at (1,z) or (0,1).
  U block(int z,bool b) const {
    U h=0;
    for(int i=0;i<=q;i++) if(i!=z) {
      int x=(i==q||z==q) ? 1 : pw((q+z-i)%q,k-1);
      require(x==1||x==q-1,"bad signed evaluation");
      h|=1u<<(2*i+((x==1)!=b));
    }
    return h;
  }
  U N(int i) const { return block(q,!i) ^ (i?full:0); }
  U P(int j,int l) const { return block(0,j) ^ (l?full:0); }
  U rep(U m) const { return min(m,m^full); }
  int r(U m) const { return tab[rep(m)]>>4; }
  int g(U m) const { return tab[rep(m)]&15; }
  int h(U m) const { int y=tab[rep(m)]; return M*(y>>4)-(y&15); }
  int metric(U m) const {
    int c=min(pop(m),n-pop(m));
    for(U z:centers) c=min(c,k+pop(z^m));
    return c;
  }
  bool at(U x,U z) const { return r(x)==k+pop(x^z); }
  bool local(U m) const {
    for(auto &f:affine) if(f(m)<m)return false;
    return true;
  }
  // Verify the dilation used in the orbit search generates every
  // nonzero multiplier. All q(q-1) affine maps are used in Local.
  void permutations() {
    U seen=0;
    for(int t=0;t<q-1;t++) seen|=1u<<pw(2,t);
    require(pop(seen)==q-1,"2 is not primitive");
    for(int a=1;a<q;a++) for(int b=0;b<q;b++) {
      affine.emplace_back(n,[=](int x){
        if(x/2==q) return x^(pw(a,k-1)!=1);
        return 2*((a*(x/2)+b)%q)+(x%2);
      });
      if ((a==1&&b==1)||(a==2&&b==0)) step.push_back(affine.back());
    }
    step.emplace_back(n,[=](int x) {
      int i=x/2, u=i==0?q:(i==q?0:pw(i,q-2));
      int twist=pw(i==0||i==q?q-1:u,k-1)!=1;
      return 2*u+((x%2)^twist);
    });
    step.emplace_back(n,[](int x){return x^1;});
    for(int z=0;z<=q;z++) for(bool b:{false,true}) {
      U m=block(z,b);
      centers.push_back(m); centers.push_back(m^full);
    }
    for(auto &f:step) for(U z:centers)
      require(find(centers.begin(),centers.end(),f(z))!=centers.end(),"center not preserved");
    for(auto &f:affine)
      require(f(N(0))==N(0) && f(N(1))==N(1),"affine action");
  }
  void read(const string &dir) {
    ifstream file(dir+"/q"+to_string(q)+".txt");
    require(bool(file),"missing correction table");
    vector<int> digits;
    char c;
    while(file>>c) {
      int v = c>='0'&&c<='9'?c-'0':(c>='a'&&c<='f'?c-'a'+10:-1);
      require(0<=v && 3*v<=M,"bad digit");
      digits.push_back(v);
    }
    vector<U> orbit;
    // Canonicalize modulo complement before BFS. This works since each
    // permutation commutes with complement. Ascending root order is rank.
    for(U x=0;x<tab.size();x++) if(tab[x]==255) {
      int c=metric(x), v=digits.at(leaders.size());
      leaders.push_back(x);
      orbit.clear();
      uint8_t tag=(c<<4)|v;
      tab[x]=tag; orbit.push_back(x);
      for(size_t i=0;i<orbit.size();i++) for(auto &f:step) {
        U y=rep(f(orbit[i]));
        if(tab[y]==255) { tab[y]=tag; orbit.push_back(y); }
        else if(tab[y]!=tag) throw runtime_error("overlapping orbits");
      }
    }
    require(leaders.size()==digits.size(),"incorrect number of orbit entries");
    tick("orbits "+to_string(leaders.size()));
  }
  // A family of 2^m submasks, indexed by local bits 0..m-1.
  static vector<U> subsets(U x) {
    vector<U> v(1u<<pop(x)); v[0]=0; U n=1;
    while(x) {
      U y=low(x); x^=y;
      for(U j=0;j<n;j++)v[n+j]=v[j]|y;
      n*=2;
    }
    return v;
  }
  // At r(X)=|X| the same equality holds on every subset by
  // 1-Lipschitzness. Check it explicitly before using the cancellation.
  // The exact F-degree equals g(X)+sum_{U=A,B,C}(g(U)-g(X\U)).
  void zero(U x) {
    if(pop(x)<3 || pop(x)>n/2 || r(x)!=pop(x)) return;
    auto masks=subsets(x);
    U all=U(masks.size()-1);
    vector<int8_t> diff(masks.size());
    for(U s=0;s<=all;s++) {
      U y=masks[s];
      if(r(y)!=pop(y))throw runtime_error("nonordinary submask");
      diff[s]=int8_t(g(y)-g(x^y));
    }
    const int gx=g(x);
    // Fix the first bit in A and the least remaining bit in C.
    for(U rem=2;rem<=all;rem+=2) {
      int base=gx+diff[all^rem];
      U choices=rem^low(rem);
      for(U b=choices;b;b=(b-1)&choices)
        stats[0].add(base+diff[b]+diff[rem^b]);
    }
  }


  Count adj=0, sparse[4]{}, cube=0;
  void squares(U x) {
    for(U i=x;i;i^=low(i)) for(U j=i^low(i);j;j^=low(j)) {
      ++adj;
      if(h(x)+h(x^low(i)^low(j)) > h(x^low(i))+h(x^low(j)))
        throw runtime_error("submodularity");
    }
  }
  void sparseZero(U x) {
    if(pop(x)<3||pop(x)>n/2||r(x)!=pop(x))return;
    for(U a:subsets(x)) if((a&low(x))&&g(x^a)>0) {
      U rem=x^a;
      U choices=rem^low(rem);
      for(U b=choices;b;b=(b-1)&choices) {
        U c=rem^b;
        if(g(x^b)>0&&g(x^c)>0) {
          if(h(x^a)<h(b)+h(c)&&h(x^b)<h(a)+h(c)&&h(x^c)<h(a)+h(b)) {
            ++sparse[0];
            if(g(x)+g(a)+g(b)+g(c)<g(x^a)+g(x^b)+g(x^c))
              throw runtime_error("sparse triple");
          }
        }
      }
    }
  }
  void cubes(U z,U w) {
    U r=z&w;
    for(U s:subsets(z^w)){
      U a=s&z,b=s&w;
      ++cube;
      if(h(s)!=h(a)+h(b)||h(r|s)+h(r)!=h(r|a)+h(r|b))
        throw runtime_error("additivity");
    }
  }

  void check(int kind,U a,U b,U c,U d) {
    int margin=h(a|b)+h(a|c)+h(a|d)-h(a)-h(b)-h(c)-h(d);
    if(margin<0) {
      cerr<<"negative at kind="<<kind<<" A,B,C,D="<<a<<","<<b<<","<<c<<","<<d<<"\n";
      throw runtime_error("counterexample");
    }
    stats[kind].add(margin);
    if (h(a|b)<h(c)+h(d) && h(a|c)<h(b)+h(d) && h(a|d)<h(b)+h(c))
      ++sparse[kind];
  }
  void one(U a,U z) {
    U avail=z&~a;
    for(U b=avail;b;b=(b-1)&avail) {
      U r=full^a^b;
      if(!r) continue;
      // C>R/2 iff C contains the leading bit of R.
      U small=r^(1u<<(31-__builtin_clz(r)));
      for(U d=small;d;d=(d-1)&small) check(1,a,b,r^d,d);
    }
  }
  void nested(U a,U w) {
    // X contains A. r(X)=k+|X xor W|<=|X^c| implies
    // 2|X\W| <= |W^c|-k. Enumerate remaining additions separately.
    int room=(n-pop(w)-k)/2-pop(a&~w);
    if(room<0)return;
    auto inside=subsets(w&~a);
    U rest=full^(w|a);
    for(U extra=rest;;extra=(extra-1)&rest) {
      if(pop(extra)<=room) for(U in:inside) {
        U r=extra|in, x=a|r;
        if(pop(r)<2 || !at(x,w))continue;
        for(U b=(r-1)&r;b;b=(b-1)&r)check(2,a,b,r^b,full^x);
      }
      if(!extra)break;
    }
  }
  void near() {
    for(int i:{0,1}) {
      U z=N(i);
      // 2|Z\A| <= |Z|-k and 2|A\Z| <= n-|Z|-k by both size bounds.
      vector<U> inside, outside;
      for(U lost:subsets(z))
        if(2*pop(lost)<=pop(z)-k)inside.push_back(z^lost);
      for(U gain:subsets(z^full))
        if(2*pop(gain)<=n-pop(z)-k)outside.push_back(gain);
      Count acount=0;
      for(U u:inside) for(U v:outside) {
        U a=u|v;
        if(!at(a,z)||!local(a)) continue;
        acount++;
        one(a,z);
        for(int j=i;j<2;j++)nested(a,N(j));
      }
      tick("local at N("+to_string(i)+") "+to_string(acount));
    }
  }
  // On Z\W the colors are A,B,D. On W\Z they are A,C,D.
  // Select B and C first, then split the remaining flexible points.
  void cross(U z,U w) {
    U p=z&~w,q=w&~z, common=z&w, other=full^(z|w);
    require(pop(p|q)==2*k,"wrong cross distance");
    for(U b=p;b;b=(b-1)&p) for(U c=q;c;c=(c-1)&q) {
      U flexible=(p^b)|(q^c);
      for(U u=flexible;;u=(u-1)&flexible) {
        U a=common|u,d=other|(flexible^u);
        if(a&&d)check(3,a,b,c,d);
        if(!u)break;
      }
    }
  }
  void run(const string &dir) {
    permutations(); read(dir);
    for(U x:leaders) {
      for(U u:{x,x^full}){ squares(u);sparseZero(u);zero(u); }
    }
    tick("ordinary");
    near();
    for(int i:{0,1})for(int j:{0,1})for(int l:{0,1}){cubes(N(i),P(j,l));cross(N(i),P(j,l));}
    tick("different directions");
    array<Count,4> expected=q==11?array<Count,4>{108589691,1795147,127636,3506696}:
                                array<Count,4>{10455165675ULL,263522239,20962210,33729224};
    cout<<"q="<<q<<" n="<<n<<" M="<<M<<" orbits="<<leaders.size()<<"\n";
    cout<<"elementary_squares="<<adj<<" additive_cube_pairs="<<cube<<"\n";
    for(int i=0;i<4;i++) {
      auto &s=stats[i];
      cout<<array<string,4>{"zero","one","nested","cross"}[i]<<" evaluations="<<s.total
          <<" minimum="<<s.minMargin<<" maximum="<<s.maxMargin<<" tight="<<s.tight<<" residual="<<sparse[i]<<endl;
      require(s.total==expected[i],"unexpected loop size");
    }
  }
};
int main(int argc,char**argv) {
  try {
    string dir=argc>1?argv[1]:"../odd";
    for(int q:{11,13}) Audit(q).run(dir);
  } catch(const exception &e) {
    cerr<<e.what()<<"\n"; return 1;
  }
}


// Untrusted search for the compact decision trees in TableResidualOne*.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main original_audit
#include "table_loop.cpp"
#undef main
#pragma GCC diagnostic pop

struct Search : Audit {
  using Audit::Audit;
  void tree(U z,U l,U b,int i) {
    U ambient=(full^z)|(l^b);
    auto masks=subsets(ambient);
    U hi=U(masks.size())-1;
    vector<int> g;
    for(auto u:masks)g.push_back(h(b)+h(u)-h(b|u));
    vector<U> cert;
    auto go=[&](auto self,U x,U y,U e)->void{
      if(!g[x]){cert.push_back(0);return;}
      if(!g[y]){cert.push_back(1);return;}
      if(g[e]>=g[x]+g[y]){cert.push_back(2);return;}
      U z=x&y;
      if(z==0)z=(x|y)^e;
      require(z,"critical pair");
      U sel=low(z);
      int best=-100000;
      for(U r=z;r;r^=low(r)) {
        U k=low(r);
        int score=(!g[x&~k]+!g[y&~k])*200000;
        score-=g[x&~k]+g[y&~k];
        for(U v=z^k;v;v^=low(v))
           score+=1000*(!g[x&~(k|low(v))]+!g[y&~(k|low(v))]);
        if(score>best){best=score;sel=k;}
      }
      bool flip=!(x&sel);
      if(flip)std::swap(x,y);
      U j=U(cert.size());
      cert.push_back(0);
      self(self,x^sel,y,e);
      cert[j]=(x==y?3:(flip?5:4)) + 8*__builtin_ctz(masks[sel]) + 256*U(cert.size());
      if(x!=y)self(self,x,y&~sel,e|sel);
    };
    go(go,hi,hi,0);
    cout<<q<<" "<<i<<" "<<z<<" "<<l<<" "<<b;
    for(U c:cert)cout<<" "<<c;
    cout<<"\n";
  }
  void all(int i) {
    U z=N(i);
    for(U l:subsets(z))if(l&&pop(l)<=(pop(z)-k)/2&&local(l))
      for(U b=l;b;b=(b-1)&l)tree(z,l,b,i);
  }
};
int main(int argc,char**argv){
  for(int p:{11,13}){
    Search v(p); v.permutations();
    v.read(argc>1?argv[1]:"../odd"); v.all(0); v.all(1);
  }
}


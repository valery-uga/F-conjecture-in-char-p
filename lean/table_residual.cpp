// Independent enumerator for TableResidualDescent's six strict gains.
// The base enumerator supplies only the height table and mask operations.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main original_audit
#include "table_loop.cpp"
#undef main
#pragma GCC diagnostic pop

struct Verify : Audit {
  using Audit::Audit;
  bool tight(U x,U y) const {
    for(U r=x;r;r^=low(r))
      if(h(x)-h(x^low(r))<=h(x|y)-h((x|y)^low(r)))return false;
    return true;
  }
  bool six(U x,U y,U z) const {
    return tight(x,y)&&tight(y,x)&&tight(x,z)&&tight(z,x)&&tight(y,z)&&tight(z,y);
  }
  bool verify(U x,U y,U z) const {
    if(!six(x,y,z))return false;
    int margin=h(x|y)+h(x|z)+h(y|z)-h(x)-h(y)-h(z)-h(x|y|z);
    require(margin>=0,"negative margin");
    cout<<"q="<<q<<" triple "<<x<<" "<<y<<" "<<z<<" margin="<<margin<<"\n";
    return true;
  }
  Count zero() const {
    Count tests=0;
    for(U leader:leaders)for(U t:{leader,full^leader}){
      if(pop(t)<3||r(t)!=pop(t)) continue;
      for(U x:subsets(t))if((x&low(t))&&g(t^x)>0){
        U rest=t^x,choices=rest^low(rest);
        for(U y=choices;y;y=(y-1)&choices){
          U z=rest^y;
          if(g(x|y)>0&&g(x|z)>0)tests+=verify(x,y,z);
        }
      }
    }
    return tests;
  }
  Count one(int i) const {
    U z=N(i);
    Count tests=0;
    for(U l:subsets(z))if(pop(l)<=(pop(z)-k)/2&&local(l)&&l){
      for(U b=l;b;b=(b-1)&l) {
        U ambient=(full^z)|(l^b);
        vector<U> minima;
        for(U y:subsets(ambient))if(y&&tight(y,b))minima.push_back(y);
        for(U y:minima)for(U w:minima)if(y<w&&!(y&w))tests+=verify(b,y,w);
      }
    }
    return tests;
  }
};
int main(int argc,char**argv){
  for(int p:{11,13}){
    Verify v(p);
    v.permutations();
    v.read(argc>1?argv[1]:"../odd");
    auto u=v.zero(),a=v.one(0),b=v.one(1);
    cout<<"q="<<p<<" ordinary="<<u<<" small="<<a<<" large="<<b<<"\n";
  }
}

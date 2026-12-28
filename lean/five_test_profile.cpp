// Profile only. Compile from lean by joining this file to the
// setup and scanning primitives of five_witness.cpp:
//   { sed '/^void check()/,$d' five_witness.cpp; cat five_test_profile.cpp; } | c++ -std=c++17 -O3 -UNDEBUG -x c++ - -o /tmp/five_profile
//   /tmp/five_profile
// The last column counts possible residual cases in FiveTestReduced.lean.
// The price bound inspects at most one orientation of each of X,Y per flag,
// hence may retain more cases than the Lean bound, never fewer.
// P rows give bands of X,Y, total, nested, dominated, cap, incompatible
// weights, cheap, reserved, residual. T rows give bands of X,Y, total,
// empty, large, opposite pairs, cheap, two reserved columns, residual.
uint64_t hist[26][26][8]{}, thist[26][26][8]{};
void summarize() {
    for(int i=12;i<=25;i++)for(int j=i;j<=25;j++)for(int t:{0,1}) {
      auto *a=t?thist[i][j]:hist[i][j];
      if(!a[0]) continue;
      cout<<(t?'T':'P')<<" "<<i<<" "<<j<<" ";for(int k=0;k<8;k++)cout<<a[k]<<" ";cout<<endl;
    }
}
vector<Word> blockSet;
void loadBlocks() {
    auto v=fields("blocksWord",1,52*40);
    for(int j=0;j<52;j++){
       Word m=0;
       for(int k=0;k<40;k++)m|=Word(v[j*40+k])<<k;
       blockSet.push_back(m);
    }
}
int priceBound(Word f, int a, int b, int u, int v) {
    int t=units(f);
    int r=min(c*min(t,52-t), min(a+u*c,b+v*c));
    if(r<=14053) return r;
    for(Word m:blockSet){
       int d=units(m^f);
       r=min(r,14053+c*min(d,52-d));
    }
    return r;
}
void profile() {
    loadBlocks();
    const int n=radius.size();
    for(int i=0;i<n;i++) {
        if(i%20000==0 || i==100 || i==600 || i==2000)
            cerr<<i<<" rows, "<<pairs<<" pairs, "<<triples<<" triples, "
                <<best.size()<<" keys, "<<clock()*1./CLOCKS_PER_SEC<<" CPU s\n";
        Word x=base[i];
        int ri=radius[i];
        for(int j=i;j<n && ri+2*radius[j]<full;j++) {
            int sum=ri+radius[j];
            for(Id v:orbit[j]) {
                Word y=mask(v);
                for(int k=(radius[j]-1)/c;k<bands && by[k].lo+sum<full;k++)
                    for(int d=0;d<2;d++)
                        by[k].scan(x^y^(d?universe:0),full-1-sum,j,
                          [&](Id u,Word,int) {
                            ++triples;
                            Word z=mask(u^(d?opposite:0));
                            int lim=sum+cost(u)+c*units(x^y^z);
                            assert(lim<full);
                            auto *a=thist[(ri-1)/c][(radius[j]-1)/c]; ++a[0];
    int v[4]={units(x&y),units(x&~y),units(y&~x),units(universe^(x|y))};
    sort(v,v+4);
    if(!v[0]){++a[1];return;}
    if(v[3]>=27 && full-(v[3]-26)*2*c<=lim) {++a[2];return;}
    int d=units(x^y);
    if(sum+c*min(d,52-d)<=lim){++a[3];return;}
    Word p=x&y,q=x&~y,l=y&~x,s=universe^(x|y);
    int m=units(p),n=units(q),w=units(l),h=units(s),r=radius[j];
    int ub=priceBound(p,ri,r,n,w)+priceBound(s,ri,r,w,n);
    int vb=priceBound(q,ri,r,m,h)+priceBound(l,ri,r,h,m);
    if(min(ub,sum)+min(vb,sum)<=lim){++a[4];return;}
    ++a[7];
                        });
            }
        }
        for(int k=(ri-1)/c;k<bands && ri+by[k].lo<full;k++)
            for(int d=0;d<2;d++)
                by[k].scan(x^(d?universe:0),full-1-ri,i,
                  [&](Id u,Word,int) {
                    ++pairs;
                    Word y=mask(u^(d?opposite:0));
                    assert(ri+cost(u)+c*units(x^y)<full);
                    auto *a=hist[(ri-1)/c][(cost(u)-1)/c]; ++a[0];
    if((x&y)==x || (x&y)==y){++a[1];return;}
    if(ri+c*units(x^y)<=cost(u)) {++a[2];return;}
    if(c*min(units(x),52-units(x))<=ri || c*min(units(y),52-units(y))<=cost(u)) {++a[3];return;}
    if(c*abs(units(x)-units(y))+2*c>=full-ri-cost(u)){++a[4];return;}
    Word p=x&y,q=x&~y,l=y&~x,s=universe^(x|y);
    int w=units(q),v=units(l);

    if(priceBound(p,ri,cost(u),w,v)+priceBound(s,ri,cost(u),v,w)<=ri+cost(u)){++a[5];return;}
    ++a[7];
                });
    }
    assert(pairs==86352154 && triples==427008);
    uint64_t leftPairs=0,leftTriples=0;
    for(auto &i:hist) for(auto &j:i) leftPairs+=j[7];
    for(auto &i:thist) for(auto &j:i) leftTriples+=j[7];
    assert(leftPairs==29138281 && leftTriples==10886);
    cerr<<"Upper bounds on residual witness tests: "<<leftPairs<<" pairs and "
        <<leftTriples<<" triples\n";
}
int main() {
    setup(); prepare(); profile(); summarize();
}

// Adaptive enumeration for FP.Three.SplitPairs in ThreePairReduceSwap.lean.
// From lean, with assertions enabled:
//   c++ -std=c++17 -O3 three_split.cpp -o /tmp/three_split
//   /tmp/three_split
//   /tmp/three_split --pairs > .lake/three-pairs.txt
//
// The last invocation emits actual representative X and second image Y,
// both as masks. These are inputs to a Lean check of the individual
// losses. The completeness of this enumeration is a separate question.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main prior_main
#include "../p3/verify.cpp"
#undef main
#pragma GCC diagnostic pop
#include <stdexcept>
using Pair=pair<Mask,Mask>;
vector<Pair> records;

void adaptive() {
    Cost worst=0;
    int sv[27]={0,0,1,2,1,4,8,6,11,22,21,36,15,11,15,36,21,22,11,6,8,4,1,2,1,0,0};
    int e[28][28][28]={};
    for(int i=0;i<=27;i++) for(int j=1;j<=27-i;j++)for(int k=1;k<=28-i-j;k++)
      e[i][j][k]=e[i][j-1][k]+e[i][j][k-1]-e[i][j-1][k-1]+sv[i+j+k-2];

    using V=pair<Cost,Mask>;
    vector<V> yp[28],zp[28];
    int ctr[64200]={};
    for(auto a:centers){yp[a.n].push_back({a.r,a.x});ctr[table[key(a.x)]]=1;}
    for(auto a:data_set)zp[a.n].push_back({a.r,a.x});
    for(auto &z:zp)sort(z.begin(),z.end());
    long totalraw=0,totalsw=0,totalbest=0;
    long actual[2][8]={};
    vector<vector<Mask>> cache(64200);
    for(auto a:centers){
      if(3*a.r>=W)break;
      vector<const Permutation*> st;
      for(auto &g:G)if(g(a.x)==a.x)st.push_back(&g);
      int x=a.n;
      for(int y=2;y<28;y++)for(int k=max(1,x+y-27);k<min(x,y);k++){
        int z=x+y-2*k;
        int B=x-k,C=y-k,A=k,D=28-A-B-C;
        Cost ca=maximum[A],cb=maximum[B],cc=maximum[C],cd=maximum[28-D];
        Cost subz=min(e[A][B][C]+cb+cc,e[B][A][D]+ca+cd);
        Cost subx=min(e[C][A][B]+ca+cb-a.r,e[A][C][D]+cc+cd-a.r);
        Cost suby=min(e[B][A][C]+ca+cc,e[A][B][D]+cb+cd);
        Cost q=ca+cb+cc+cd-a.r-138;
        Cost yl=max(a.r,minimum[y]),yu=min({suby-138,(W-a.r-1)/2,q-minimum[z]});
        Cost zu=min({subz-138,q-yl});
        if(subx<=137||yu<yl||zu<minimum[z])continue;
        // The second center is sorted by price, then mask.
        auto l=lower_bound(yp[y].begin(),yp[y].end(),V{yl,yl==a.r?a.x:0u});
        auto h=upper_bound(yp[y].begin(),yp[y].end(),V{yu,finite});
        if(l>=h)continue;
        auto ctY=h-l;
        auto ctZ=upper_bound(zp[z].begin(),zp[z].end(),V{zu,finite})-zp[z].begin();
        auto opt=ctY;
        // Compare the two lists at each price cutoff. The intervals in
        // directRange and transposedRange depend only on dimensions and prices.
        Cost theta=W;
        for(auto it=l;it!=h&&it-l<opt;it++){
         if(it!=l&&it->first==(it-1)->first)continue;
         auto nu=min(subz-138,q-it->first);
         auto nz=upper_bound(zp[z].begin(),zp[z].end(),V{nu,finite})-zp[z].begin();
         if(it-l+nz<opt){opt=it-l+nz;theta=it->first;}
        }
        totalraw+=ctY;totalsw+=min(ctY,ctZ);totalbest+=opt;
        auto scan=[&](V b,int side){
          auto &o=cache[table[key(b.second)]];
          if(o.empty()){
             for(auto &g:G)o.push_back(g(b.second));
             sort(o.begin(),o.end());o.erase(unique(o.begin(),o.end()),o.end());
          }
          long *t=actual[side]; t[0]++;t[1]+=o.size();
          for(auto m:o){
            Mask Y=side?(m^a.x):m;
            if(pop(Y&a.x)!=k||pop(Y)!=y)continue;
            t[2]++;
            bool minimal=true;
            for(size_t i=0;i<st.size();i++)if((*st[i])(Y)<Y){minimal=false;break;}
            if(!minimal)continue;
            t[3]++;
            Mask Z=Y^a.x;
            Cost py=side?value(Y):b.first,pz=side?b.first:value(Z);
            if(side&&(!ctr[table[key(Y)]]||py<theta||py>yu||V(py,data_set[table[key(Y)]].x)<V(a.r,a.x))) continue;
            if(pz+py>q||pz>subz-138)continue;
            t[4]++;
            Mask s=Y&a.x;
            // A single price lookup for the widest flag.
            int width[4]={min(A,28-A),min(B,28-B),min(C,28-C),min(D,28-D)};
            long hi[4]={ca,cb,cc,cd};Mask flags[4]={s,a.x^s,Y^s,a.x|Y};
            int pick=max_element(width,width+4)-width;
            Cost saving=hi[pick]-value(flags[pick]);
            if(q-py-saving-pz<0)continue;
            t[5]++;
            records.push_back({a.x,Y});
            Cost deficit=value(s)+value(a.x^s)+value(Y^s)+value(a.x|Y)-a.r-py-pz;
            worst=max(worst,deficit);
          }
        };
        for(auto it=l;it!=h&&it->first<theta;it++)scan(*it,0);
        for(auto b:zp[z]){
          if(b.first>min(subz-138,q-theta))break;
          scan(b,1);
        }
      }
    }
    cerr<<"Jobs by overlap: direct-only "<<totalraw<<", either list "<<totalsw
        <<", split "<<totalbest<<"\n";
    cerr<<"Direct then transposed: jobs, distinct images per job, matching overlaps,\n"
          "minimal masks (missing-pair lookups), first flags, full tests\n";
    for(auto &r:actual) {
        for(int i=0;i<6;++i)cerr<<r[i]<<" ";
        cerr<<"\n";
    }
    sort(records.begin(),records.end());
    assert(adjacent_find(records.begin(),records.end())==records.end());
    cerr<<"Residual pairs "<<records.size()<<", maximum loss "<<worst<<"\n";
    assert(worst==137&&records.size()==7820);
}
int main(int argc,char** argv) {
    if(argc>2 || (argc==2 && string(argv[1])!="--pairs"))
        throw runtime_error("usage: three_split [--pairs]");
    auto output=cout.rdbuf(cerr.rdbuf());
    symmetry();
    read_data("../p3/weights.txt");
    error_bound();
    cout.rdbuf(output);
    adaptive();
    if(argc==2)for(auto [x,y]:records)cout<<x<<" "<<y<<"\n";
}

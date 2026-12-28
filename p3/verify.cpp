// Exact certificate for the Paley curve. Compile as C++17 with assertions.
#ifdef NDEBUG
#error This verifier requires assertions.
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Cost = int64_t;
using Mask = uint32_t;
using Id = uint16_t;
constexpr int size_field=27;
constexpr Mask star=1u<<27, finite=star-1;
constexpr int no_id=65535;
int pop(Mask x){return __builtin_popcount(x);}
int low(Mask x){return __builtin_ctz(x);}
Mask bit(int i){return 1u<<i;}

// F_27 = F_3[u]/(u^3-u+1). Digits are coefficients of 1,u,u^2.
int enc(int x,int y,int z){
    auto rem=[](int a){return (a%3+3)%3;};
    return rem(x)+3*rem(y)+9*rem(z);
}
int add(int a,int b){
    return enc(a%3+b%3,(a/3)%3+(b/3)%3,a/9+b/9);
}
int mul(int a,int b){
    int x=a%3,y=a/3%3,z=a/9;
    int s=b%3,t=b/3%3,u=b/9;
    int d=y*u+z*t,e=z*u;
    return enc(x*s-d,x*t+y*s+d-e,x*u+y*t+z*s+e);
}
int power(int a,int n){
    int b=1;
    while(n--)b=mul(b,a);
    return b;
}
struct Permutation{
    Mask image[3][512];
    explicit Permutation(const array<int,27>& p){
        for(int j=0;j<3;j++){
            image[j][0]=0;
            for(int k=1;k<512;k++)
                image[j][k]=image[j][k&(k-1)]|bit(p[j*9+low(k)]);
        }
        assert((*this)(finite)==finite);
    }
    Mask operator()(Mask x)const{
        return image[0][x&511]|image[1][(x>>9)&511]|image[2][x>>18];
    }
};
vector<Permutation> G;
array<int,512> shift,index_of;
int tr[9][512];
vector<Id> table;

// Two masks with the same key differ by a translation in <1,u>.
int key(Mask x){
    const int s=shift[x&511];
    return (index_of[x&511]<<18)|(tr[s][(x>>9)&511]<<9)|tr[s][x>>18];
}
void symmetry(){
    for(int a=1;a<27;a++)assert(power(a,26)==1);
    G.reserve(2106);
    for(int r:{1,3,9})for(int a=1;a<27;a++)for(int b=0;b<27;b++){
        array<int,27> p;
        for(int i=0;i<27;i++)p[i]=add(mul(a,power(i,r)),b);
        G.emplace_back(p);
    }
    assert(G.size()==2106);
    for(int s=0;s<9;s++)for(int x=1;x<512;x++)
        tr[s][x]=tr[s][x&(x-1)]|bit(add(low(x),s));
    int count=0;
    for(int x=0;x<512;x++){
        int s=0;
        for(int j=1;j<9;j++)if(tr[j][x]<tr[s][x])s=j;
        int u=tr[s][x];
        shift[x]=s;
        if(u==x)index_of[x]=count++;
        else index_of[x]=index_of[u];
    }
    assert(count==64);
    table.assign(count<<18,no_id);
}
struct Entry{
    Mask x;
    Cost r;
    int n;
};
vector<Entry> data_set;
vector<Cost> h;
Cost w,tau,W,gamma,correction;
Mask full_mask;
int nlabels;
inline Cost value(Mask x){return h[table[key(x)]];}
Cost weight(Mask x){return pop(x&finite)*w+(x&star?tau:0);}
void read_data(const string& name){
    ifstream f(name);
    assert(f);
    int n;
    f>>nlabels>>w>>tau>>gamma>>correction>>n;
    assert((nlabels==28&&tau>gamma)||(nlabels==27&&tau==0));
    assert(n==64200&&w>gamma&&gamma>=0&&correction>0);
    full_mask=nlabels==28?(finite|star):finite;
    W=weight(full_mask);
    data_set.reserve(n);
    h.reserve(n);
    for(int i=0;i<n;i++){
        Mask x;
        Cost r;
        f>>x>>r;
        assert(f&&x<=finite&&r>=0&&r<=min(weight(x),W-weight(x)));
        if(i)assert(data_set.back().x<x);
        data_set.push_back({x,r,pop(x)});
        h.push_back(r);
        for(const auto& g:G){
            Mask y=g(x);
            assert(x<=y);
            Id& j=table[key(y)];
            assert(j==i||j==no_id);
            j=i;
        }
    }
    string extra;
    assert(!(f>>extra));
    for(Id j:table)assert(j!=no_id);
    assert(value(0)==0&&value(finite)==tau);
    for(int i=0;i<27;i++)assert(value(bit(i))==w);
    if(nlabels==27)
        for(auto a:data_set)assert(a.r==value(finite^a.x));
    cout<<"Label count "<<nlabels<<", group order "<<G.size()
        <<", orbit count "<<n<<"\n";
}
Cost degree(){
    set<Mask> blocks;
    Cost ans=-378*w-12*tau;
    int count[27][27]={};
    for(int z=0;z<27;z++){
        for(int sign:{1,2}){
            Mask x=0;
            for(int i=0;i<27;i++)if(power(add(z,mul(2,i)),13)==sign)x|=bit(i);
            assert(pop(x)==13&&blocks.insert(x).second);
            for(int i=0;i<27;i++)if(x&bit(i))for(int j=0;j<=i;j++)if(x&bit(j))count[i][j]++;
            ans+=value(x);
        }
    }
    for(int i=0;i<27;i++)for(int j=0;j<=i;j++)assert(count[i][j]==(i==j?26:12));
    cout<<"Block cost "<<value(*blocks.begin())<<", initial degree "<<ans<<"\n";
    for(auto x:blocks)assert(value(x)==value(*blocks.begin()));
    return ans+(378+(nlabels==28?12:0)-54)*correction;
}

vector<Entry> centers;
Cost minimum[28],maximum[28];
Cost descent_bound(){
    array<Cost,27> sigma={};
    fill(minimum,minimum+28,W);
    for(auto a:data_set){
        Mask x=a.x;
        int n=a.n;
        minimum[n]=min(minimum[n],a.r);
        maximum[n]=max(maximum[n],a.r);
        Cost gap=W;
        for(int i=0;i<27;i++)gap=min(gap,value(x^bit(i))+w-a.r);
        if(nlabels==28)gap=min(gap,value(finite^x)+tau-a.r);
        if(x&&x!=full_mask&&gap>gamma)centers.push_back(a);
        // Finite elementary squares and their complements.
        for(Mask y=x;y;y&=y-1){
            Mask b=y&-y,z=x^b;
            for(Mask u=y&(y-1);u;u&=u-1){
                Mask p=u&-u;
                Cost d=a.r+value(z^p)-value(z)-value(x^p);
                sigma[n-2]=max(sigma[n-2],d);
                sigma[nlabels-n]=max(sigma[nlabels-n],d);
            }
            if(nlabels==28){
                Cost d=value(z)+value(finite^x)-a.r-value(finite^z);
                sigma[n-1]=max(sigma[n-1],d);
                sigma[27-n]=max(sigma[27-n],d);
            }
        }
    }
    // In Lemma 5.2 the two marginal errors use disjoint intervals of
    // cardinalities, so together they cost at most one sum of sigma[k].
    Cost total_sigma=accumulate(sigma.begin(),sigma.end(),Cost(0));
    Cost step_loss=gamma+total_sigma;
    int steps=int((2*W)/(3*(w-gamma)));
    if(nlabels==28)steps=2*steps+2;
    cout<<"Sum of elementary errors "<<total_sigma<<", loss per step at most "<<step_loss
        <<", descent steps at most "<<steps<<"\n";
    cout<<"Nonempty center orbits "<<centers.size()<<"\n";
    sort(centers.begin(),centers.end(),[](Entry a,Entry b){
        return a.r<b.r||(a.r==b.r&&a.x<b.x);
    });
    return steps*step_loss;
}

Cost check_pairs(){
    Cost worst=0;
    int64_t pairs=0,third_costs=0,flag_tests=0;
    vector<vector<Mask>> orbit(centers.size());
    for(size_t i=0;i<centers.size();i++){
        auto a=centers[i];
        if(3*a.r>=W)break;
        for(size_t j=i;j<centers.size();j++){
            auto b=centers[j];
            Cost r=a.r+b.r;
            if(r+b.r>=W)break;
            if(orbit[j].empty()){
                auto& t=orbit[j];
                for(auto& g:G)t.push_back(g(b.x));
                sort(t.begin(),t.end());
                t.erase(unique(t.begin(),t.end()),t.end());
            }
            pairs+=orbit[j].size();
            // For k=|X intersect Y|, bound the four flag costs by size.
            Cost need[28];
            bool possible=false;
            for(int k=max(0,a.n+b.n-27);k<=min(a.n,b.n);k++){
                Cost q=maximum[k]+maximum[a.n-k]+maximum[b.n-k]+maximum[a.n+b.n-k]-r;
                need[k]=(q>minimum[a.n+b.n-2*k]?q:-1);
                if(need[k]>0)possible=true;
            }
            if(!possible)continue;
            for(Mask y:orbit[j]){
                Mask s=a.x&y;
                Cost q=need[pop(s)];
                if(q<0)continue;
                ++third_costs;
                Cost z=value(a.x^y);
                if(z>=q)continue;
                ++flag_tests;
                Cost deficit=value(s)+value(a.x^s)+value(y^s)+value(a.x|y)-r-z;
                worst=max(worst,deficit);
            }
        }
    }
    cout<<"Pairs "<<pairs<<", third costs "<<third_costs<<", full tests "<<flag_tests<<"\n";
    cout<<"Largest pair defect "<<worst<<"\n";
    return worst;
}

int main(int argc,char** argv){
    symmetry();
    read_data(argc>1?argv[1]:"weights.txt");
    Cost final_degree=degree();
    Cost bound=descent_bound();
    bound+=check_pairs();
    cout<<"Defect bound "<<bound<<", correction "<<correction
        <<", minimum F-degree at least "<<correction-bound
        <<", final degree "<<final_degree<<endl;
    if(nlabels==28)assert(bound<=31107); // Lemma 5.2
    assert(bound<=correction&&final_degree<0);
}

// Generates untrusted routing hints, checked by ThreeSquare*.lean.
// Every lane stores one bit in each of 91 words of length 65536.
// The first 31 switches (a Beneš network) permute the source rows,
// the next 16 broadcast duplicates in contiguous runs, and another
// 31 switches deliver copies to their destination. The final 13 words
// encode translations, powers of the generator with code 3, and Frobenius.
// Lean proves soundness directly for arbitrary routing and control bits.
// The file format uses the little-endian word order of x86 and ARM Macs.
// c++ -O3 -std=c++17 three_test_routes.cpp -o .lake/three-routes && .lake/three-routes
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main independent_check_main
#include "three_test.cpp"
#undef main
#pragma GCC diagnostic pop
#include <cstdio>
namespace {
constexpr int N = 65536;
using Order = std::vector<int>;
using Bits = std::array<uint64_t, N/64>;
using Plan = std::array<Bits, 91>;
void mark(Bits& b,int i) { b[i/64] |= uint64_t(1)<<(i%64); }
void permutation(const Order& p, Plan& plan,int left, int right, int base,int stride) {
    const int n=p.size();
    if(n==2) {
        if(p[0]) mark(plan[left],base);
        return;
    }
    Order inv(n), color(n,-1), stack;
    for(int i=0;i<n;i++)inv[p[i]]=i;
    for(int i=0;i<n;i++)if(color[i]<0){
        color[i]=0;
        stack.push_back(i);
        while(!stack.empty()){
            int t=stack.back();
            stack.pop_back();
            for (int j:{t^1,inv[p[t]^1]}) if(color[j]<0) {
                color[j]=1-color[t];
                stack.push_back(j);
            }
        }
    }
    Order sub[2]={Order(n/2),Order(n/2)};
    for(int j=0;j<n;j++){
        int k=color[j];
        if((p[j]&1)!=k)mark(plan[left],base+(p[j]&~1)*stride);
        if((j&1)!=k)mark(plan[right],base+(j&~1)*stride);
        sub[k][j/2]=p[j]/2;
    }
    for(int k=0;k<2;k++)permutation(sub[k],plan,left+1,right-1,base+k*stride,stride*2);
}
void routing(const Order& source,Plan& plan) {
    Order idx(N), first(N,-1),last(N),used(N);
    std::iota(idx.begin(),idx.end(),0);
    std::sort(idx.begin(),idx.end(),[&](int j,int k) {
        return std::tie(source[j],j)<std::tie(source[k],k);
    });
    int start=0;
    for(int j=0;j<N;++j){
        last[idx[j]]=j;
        int s=source[idx[j]];
        if(!used[s]){
            used[s]=1; start=j; first[j]=s;
        }else mark(plan[31+31-__builtin_clz(j-start)],j);
    }
    int pos=0;
    for(int& a:first)if(a==-1){
        while(used[pos])pos++;
        a=pos++;
    }
    permutation(first,plan,0,30,0,1);
    permutation(last,plan,47,77,0,1);
}
}
#ifndef FP_THREE_NO_MAIN
int main(){
    read("../p3/weights.txt");
    std::vector<Row> by(all+1);
    for(auto r:entries)for(Row g=0;g<group.size();g++)by[group[g](r.x)]=g;
    int power[27]={},a=1;
    for(int j=0;j<26;j++){power[a]=j;a=prod(a,3);}
    std::ofstream file(".lake/three-routes.new",std::ios::binary);
    std::vector<std::pair<int,int>> tests;
    for(int j=0;j<=27;j++) tests.emplace_back(j,j);
    for(int k=1;k<27;k++)for(int j=0;j<k;j++)tests.emplace_back(j,k);
    for (auto [j,lane] : tests) {
        Plan plan{};
        Order source(N);
        for(int i=0;i<(int)entries.size();i++){
            Mask x=entries[i].x;
            Mask target=(j==27?all^x:x & ~(1u<<j));
            if(lane!=j) target = (x&(1u<<j)) && (x&(1u<<lane)) ?
               target & ~(1u<<lane) : 0;
            source[i]=owner[target];
            int g=by[target], k=g%3, b=(g/3)%27, l=power[g/81+1];
            for(int h=0;h<3;h++,b/=3) if(b%3) mark(plan[78+h*2+b%3-1],i);
            for(int h=0;h<5;h++)if(l&(1<<h))mark(plan[84+h],i);
            if(k)mark(plan[89+k-1],i);
        }
        routing(source,plan);
        if (j==lane) file.write(reinterpret_cast<const char*>(&plan),sizeof(plan));
        else {
            std::string path=".lake/three-routes-"+std::to_string(j+lane*(lane-1)/2)+".bin";
            std::ofstream part(path,std::ios::binary);
            part.write(reinterpret_cast<const char*>(&plan),sizeof(plan));
            require(bool(part),"failed to write finite routes");
        }
    }
    require(bool(file),"cannot write routing hints");
    file.close();
    require(!std::rename(".lake/three-routes.new",".lake/three-routes.bin"),"cannot write");
    std::cout<<"Wrote hints for complementation, 27 single deletions and 351 double deletions.\n";
    return 0;
}
#endif

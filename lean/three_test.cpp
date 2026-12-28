// Independent evaluator for FP.Three.SquareTests and FP.Three.Pairs.
// c++ -std=c++17 -O3 three_test.cpp -o /tmp/three_test && /tmp/three_test
// Run from lean. The full 27-bit lookup occupies 256 MiB.
// Every semilinear map is tested, including repetitions in short orbits.
// The two cardinality and difference screens are counted for comparison.
// Neither screen skips a deficit evaluation.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

namespace {
using Mask = uint32_t;
using Row = uint16_t;
using Cost = int64_t;
constexpr Mask all = (Mask(1) << 27) - 1;
constexpr Row missing = 65535;
constexpr Cost w = 373573210, tau = 86476670, W = 27*w+tau;
constexpr int sigma[27] = {
  0,0,1,2,1,4,8,6,11,22,21,36,15,11,15,36,21,22,11,6,8,4,1,2,1,0,0};
void require(bool p, const std::string &what) {
    if (!p) throw std::runtime_error(what);
}
int size(Mask x) { return __builtin_popcount(x); }

// F₃[t]/(t³-t+1). Polynomial convolution followed by long reduction.
int prod(int x, int y) {
    int c[5] = {};
    for (int i=0; i<3; ++i,x/=3) {
        int t=y;
        for (int j=0; j<3; ++j,t/=3) c[i+j]+=(x%3)*(t%3);
    }
    for (int i=4; i>=3; --i) {
        c[i-2]+=c[i];
        c[i-3]-=c[i];
    }
    int z=0;
    for (int i=2; i>=0; --i) z=3*z+(c[i]%3+3)%3;
    return z;
}
int plus(int x, int y) {
    int z=0;
    for (int j=1; j<=9; j*=3) z+=j*((x/j+y/j)%3);
    return z;
}

struct Map {
    std::array<Mask,27> columns;
    Map(int a, int b, int k) {
        Mask seen=0;
        for (int i=0;i<27;++i) {
            int t=i;
            for (int j=0;j<k;++j) t=prod(t,prod(t,t));
            seen |= columns[i]=Mask(1)<<plus(prod(a,t),b);
        }
        require(seen==all,"nonpermutation");
    }
    Mask operator()(Mask x) const {
        Mask y=0;
        while(x) {
            y |= columns[__builtin_ctz(x)];
            x &= x-1;
        }
        return y;
    }
};
struct Entry { Mask x; Cost h; int d; };
std::vector<Entry> entries;
std::vector<Map> group;
std::vector<Row> owner;
Cost lo[28],hi[28];
Cost cost(Mask x) { return entries[owner[x]].h; }

void read(const char* path) {
    for (int a=1;a<=26;++a)
        for (int b=0;b<=26;++b)
            for (int k=0;k<3;++k) group.emplace_back(a,b,k);
    std::fill(lo,lo+28,W);
    std::ifstream file(path);
    std::string head;
    std::getline(file,head);
    require(head=="28 373573210 86476670 550 32000 64200","bad header");
    owner.assign(size_t(all)+1,missing);
    for (Row r=0;r<64200;++r) {
        Mask x;
        Cost h;
        require(bool(file>>x>>h) && x<=all && h>=0 &&
                (!r || entries.back().x < x),"bad row");
        int d=size(x);
        entries.push_back({x,h,d});
        lo[d]=std::min(lo[d],h);
        hi[d]=std::max(hi[d],h);
        for (const Map &g: group) {
            Mask y=g(x);
            if(y<x || (owner[y]!=r && owner[y]!=missing))
                throw std::runtime_error("invalid orbit representative");
            owner[y]=r;
        }
    }
    require(!(file>>head),"extra data");
    require(std::find(owner.begin(),owner.end(),missing)==owner.end(),"missing orbit");
    std::cout<<"Covered "<<owner.size()<<" masks with "<<entries.size()<<" rows and "
             <<group.size()<<" maps.\n"<<std::flush;
}

void verify() {
    std::vector<Row> active;
    constexpr Cost threshold=550, correction=32000;
    require(cost(0)==0 && cost(all)==tau,"empty set or extra mark");
    for(int i=0;i<27;++i) require(cost(Mask(1)<<i)==w,"finite singleton");
    int64_t finite=0,mixed=0;
    std::array<Cost,27> levels{};
    for(Row r=0;r<entries.size();++r) {
        auto [x,p,d]=entries[r];
        require(p<=std::min(d*w,W-d*w),"weight bound");
        Cost gap=cost(all^x)+tau-p;
        for (int i=0;i<27;++i) {
            Mask xi=x^(Mask(1)<<i);
            Cost qi=cost(xi);
            gap=std::min(gap,qi+w-p);
            if(xi>x) continue;
            ++mixed;
            Cost edge=qi+cost(all^x)-p-cost(all^xi);
            levels[d-1]=std::max(levels[d-1],edge);
            if(edge>sigma[d-1]) throw std::runtime_error("Tests.mixed");
            for(int j=i+1;j<27;++j) if(x & (Mask(1)<<j)) {
                ++finite;
                Cost square=p+cost(xi^(Mask(1)<<j))-qi-cost(x^(Mask(1)<<j));
                levels[d-2]=std::max(levels[d-2],square);
                if(square>sigma[d-2]) throw std::runtime_error("Tests.finite");
            }
        }
        if(x && gap>threshold) active.push_back(r);
    }
    Cost total=0;
    for(int j=0;j<27;++j) {
        Cost maximum=std::max(levels[j],levels[26-j]);
        require(maximum==sigma[j],"different square maximum");
        total+=maximum;
    }
    std::cout<<finite<<" finite and "<<mixed<<" mixed squares, "
        <<active.size()<<" active rows.\n"<<std::flush;

    std::sort(active.begin(),active.end(),[](Row i, Row j){
        return std::tie(entries[i].h,i)<std::tie(entries[j].h,j);
    });
    // The outer variable is the *second* center. The group acts on it.
    // Do not deduplicate images. Also count the distinct masks for comparison.
    int64_t first=0,second=0,full=0,distinct=0,eligible=0;
    Cost worst=std::numeric_limits<Cost>::min(), screenedWorst=worst;
    std::vector<Mask> images(group.size());
    for(Row b:active) {
        const auto [y,q,e]=entries[b];
        if(entries[active.front()].h+2*q>=W) break;
        for(int k=0;k<(int)group.size();++k) images[k]=group[k](y);
        auto copy=images;
        std::sort(copy.begin(),copy.end());
        int unique=std::unique(copy.begin(),copy.end())-copy.begin();
        for(Row a:active) {
            const auto [x,p,d]=entries[a];
            if(std::tie(p,x)>std::tie(q,y) || 3*p>=W || p+2*q>=W) break;
            ++eligible;
            distinct+=unique;
            first+=images.size();
            for(Mask z:images) {
                int k=size(x&z);
                Cost need=hi[k]+hi[d-k]+hi[e-k]+hi[d+e-k]-p-q;
                Cost diff=cost(x^z);
                Cost test=cost(x&z)+cost(x&~z)+cost(z&~x)+cost(x|z)-p-q-diff;
                if(test>137) throw std::runtime_error("Pairs.tests");
                worst=std::max(worst,test);
                if(lo[d+e-2*k]<need) {
                    ++second;
                    if(diff<need) {
                        ++full;
                        screenedWorst=std::max(screenedWorst,test);
                    }
                }
            }
        }
    }
    std::cout<<eligible<<" ordered pairs of rows, "<<first<<" group images ("
             <<distinct<<" distinct within pairs). All deficits evaluated, maximum "<<worst<<".\n"
             <<second<<" would pass the cardinality filter, "<<full
             <<" would pass both filters, maximum "<<screenedWorst<<".\n";
    // Lemma 5.2 uses the sum of the square errors only once per move.
    const Cost finite_moves=2*W/(3*(w-threshold));
    const Cost moves=2*finite_moves+2;
    const Cost bound=std::max(Cost(0),worst)+moves*(threshold+total);
    require(total==265 && worst==137 && bound==31107,"Lemma 5.2");
    std::cout<<"Defect bound "<<worst<<" + "<<moves<<" * ("<<threshold
             <<" + "<<total<<") = "<<bound<<", F-degree at least "
             <<correction-bound<<".\n";
}
}
int main(int argc,char** argv) {
    read(argc>1?argv[1]:"../p3/weights.txt");
    verify();
}

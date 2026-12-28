// Independent finite witness checker for FP.Five.Tests in FiveReduction.lean.
// Build: c++ -std=c++17 -O3 -UNDEBUG five_witness.cpp -o /tmp/five_witness
// Run from lean: /tmp/five_witness
// No computed value of h is trusted. Every upper bound in a test is
// re-evaluated on the actual flag using its family, permutation, and sign.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error assertions must be active
#endif
using namespace std;
using Word = uint64_t;
using Id = uint32_t;
constexpr Word universe=(1ULL<<40)-1;
constexpr int c=1081, full=52*c, bands=26;
constexpr Id none=0x7fffffffu, opposite=0x80000000u;
constexpr unsigned bucketN=1<<12;
Word doubled;
array<array<array<Word,256>,5>,24> table;
int inverseG[24], productG[24][24];
vector<int> radius;
vector<Word> base;
vector<array<Word,24>> images;
vector<vector<Id>> orbit;
unordered_map<Word,Id> best;

Word field(const string& name) {
    ifstream stream("FiveWords.lean");
    string line;
    while(getline(stream,line)) if(line.find("def "+name+" ")==0) {
        return stoull(line.substr(line.find("0x")),nullptr,16);
    }
    abort();
}
vector<int> fields(const string& name, int width,int count) {
    ifstream stream("FiveWords.lean");
    string s;
    while(getline(stream,s)) if(s.find("def "+name+" ")==0) {
        s=s.substr(s.find("0x")+2);
        reverse(s.begin(),s.end());
        vector<int> out(count);
        for (int i=0;i<count*width;i++) {
            if (size_t(i/4)>=s.size()) break;
            int d=s[i/4]<='9'?s[i/4]-'0':s[i/4]-'a'+10;
            out[i/width]|=((d>>(i%4))&1)<<(i%width);
        }
        return out;
    }
    abort();
}
inline Word act(int g,Word x) {
    const auto& a=table[g];
    return a[0][x&255]|a[1][x>>8&255]|a[2][x>>16&255]|
           a[3][x>>24&255]|a[4][x>>32&255];
}
inline int units(Word x) {
    return __builtin_popcountll(x)+__builtin_popcountll(x&doubled);
}
inline Word mask(Id id) {
    auto u=id&none;
    Word x=u==none?0:images[u/24][u%24];
    return (id&opposite)?universe^x:x;
}
inline int cost(Id id) {
    auto u=id&none;
    return u==none?0:radius[u/24];
}
inline int price(Word x,Id id) { return cost(id)+c*units(x^mask(id)); }
pair<Word,int> canonical(Word x) {
    Word y=universe;
    int pos=0;
    for (int g=0;g<24;g++) {
        Word z=act(g,x);
        int h=(z>universe/2);
        if(h) z^=universe;
        if(z<y) { y=z; pos=g+24*h; }
    }
    return {y,pos};
}
Id mapId(Id id,int k) {
    if(k>=24) { id^=opposite; k-=24; }
    Id u=id&none;
    if(u==none) return id;
    return ((u/24)*24+productG[u%24][k]) | (id&opposite);
}
void setup() {
    doubled=field("singlesWord");
    assert(__builtin_popcountll(doubled)==12);
    auto v=fields("actionsWord",6,24*40);
    auto inv=fields("inversesWord",5,24), prod=fields("productsWord",5,24*24);
    for(int g=0;g<24;g++) {
        inverseG[g]=inv[g];
        for(int h=0;h<24;h++) productG[g][h]=prod[g*24+h];
        for(int i=0;i<40;i++) {
            int j=v[g*40+i];
            assert(j<40);
            for(int x=0;x<256;x++) if(x>>(j%8)&1) table[g][j/8][x]|=1ULL<<i;
        }
        assert(act(g,universe)==universe && act(g,doubled)==doubled);
    }
    for(int i=0;i<40;i++) for(int g=0;g<24;g++) {
        Word bit=1ULL<<i;
        assert(act(0,bit)==bit && act(inverseG[g],act(g,bit))==bit);
        for(int h=0;h<24;h++)
            assert(act(productG[g][h],bit)==act(h,act(g,bit)));
    }
    ifstream input("../p5/centers40.txt");
    string header;
    getline(input,header);
    assert(header=="12 0 2 4 6 8 10 12 27 36 41 43 50 1081");
    Word x; int r,n;
    best.reserve(2500000);
    images.reserve(480070); orbit.reserve(480070);
    size_t cells=0;
    while(input>>x>>r>>n) {
        assert(0<x && x<universe && 14029<=r && r<26*c);
        int i=radius.size();
        assert(!i || radius.back()<=r);
        base.push_back(x); radius.push_back(r);
        auto& a=images.emplace_back();
        auto& o=orbit.emplace_back();
        o.reserve(n);
        for(int g=0;g<24;g++) {
            a[g]=act(g,x);
            if(find(a.begin(),a.begin()+g,a[g])==a.begin()+g) o.push_back(24*i+g);
        }
        assert(int(o.size())==n);
        cells+=n;
        auto [y,k]=canonical(x);
        Id id=mapId(24*i,k);
        assert(mask(id)==y);
        best.emplace(y,id);
    }
    assert(input.eof() && base.size()==480070 && cells==11472372);
    cerr<<cells<<" distinct within-orbit representatives, "<<best.size()<<" canonical keys\n";
}

// The 12 coordinates of weight 2c play the role of a coarse metric.
// For each query, a precomputed list of XOR differences exhausts
// all keys of admissible distance. The other coordinates are tested
// exactly. Orbit members are stored once, never replacing a center
// by a higher-radius center with the same key.
inline unsigned key(Word x) {
    return (x&127) | ((x>>19&1)<<7) | ((x>>28&1)<<8) |
           ((x>>31&3)<<9) | ((x>>39&1)<<11);
}
array<vector<unsigned>,13> masks;
struct Item { Word packed; };
struct Band {
    int lo=full;
    vector<Item> items;
    array<unsigned,bucketN+1> offs{};
    void finish() {
        for(auto v:items) ++offs[key(v.packed&universe)+1];
        for(int j=0; j<4096; ++j) offs[j+1]+=offs[j];
        auto p=offs;
        vector<Item> tmp(items.size());
        for(auto v:items) tmp[p[key(v.packed&universe)]++]=v;
        items.swap(tmp);
    }
    template<class F> inline void scan(Word x,int limit, int first, F body) const {
        if(limit<lo) return;
        int d=(limit-lo)/c;
        auto part=[&](unsigned a,unsigned b) {
            for(unsigned k=a;k<b;k++) {
                auto e=items[k].packed;
                auto m=e&universe;
                int n=units(x^m);
                if(n>d) continue;
                Id id=e>>40;
                if(int(id/24)<first) continue;
                int r=radius[id/24];
                if(n*c+r<=limit) body(id,m,n*c+r);
            }
        };
        if (items.size()<700 || d>=10) return part(0,items.size());
        auto u=key(x);
        for(auto f:masks[d/2]) part(offs[u^f],offs[(u^f)+1]);
    }
};
array<Band,bands> by;
void prepare() {
    Word positions=0;
    for(int i=0;i<40;i++) if(key(1ULL<<i)) positions|=1ULL<<i;
    assert(positions==doubled && key(doubled)==4095);
    for(int i=0;i<4096;i++) for(int h=__builtin_popcount(i);h<=12;h++) masks[h].push_back(i);
    for(unsigned i=0;i<base.size();i++) {
        auto& b=by[(radius[i]-1)/c];
        b.lo=min(b.lo,radius[i]);
        for(Id u:orbit[i]) {
            assert(u<(1u<<24));
            b.items.push_back({mask(u) | (Word(u)<<40)});
        }
    }
    for(auto& b:by) b.finish();
}
struct Flag {
    Word x;
    Id witness;
    int value;
    Word key;
    int toCanonical;
    void reset(Word a) {
        x=a;
        witness=(units(x)>26)?(none|opposite):none;
        value=price(x,witness);
        if(value<=radius[0]) return;
        auto r=canonical(x);
        key=r.first; toCanonical=r.second;
        auto it=best.find(key);
        if(it!=best.end()) offer(it->second);
    }
    void offer(Id u) {
        int g=toCanonical%24;
        Id id=mapId(u,inverseG[g]+24*(toCanonical/24));
        int actual=price(x,id);
        if(actual<value) { value=actual; witness=id; }
    }
    void improve() {
        if(value<=radius[0]) return;
        Id prev=witness;
        for(int b=12;b<bands && by[b].lo<value;b++) {
            for(int d=0;d<2;d++) {
                by[b].scan(key^(d?universe:0),value-1,0,
                  [&](Id u,Word,int v) {
                    if(v<value) {
                        offer(u^(d?opposite:0));
                        assert(value==v);
                    }
                });
            }
        }
        if(prev!=witness && best.size()<3500000)
            best[key]=mapId(witness,toCanonical);
    }
};
uint64_t pairs=0,triples=0,upgrades=0;
template<int K> void verify(array<Word,K> x,int limit) {
    Flag f[K]{};
    int sum=0;
    for(int j=0;j<K;j++) { f[j].reset(x[j]); sum+=f[j].value; }
    if(sum>limit) {
        ++upgrades;
        if(f[0].value < f[1].value) swap(f[0],f[1]);
        for(int j=0;j<K && sum>limit;j++) {
            sum-=f[j].value;
            f[j].improve();
            sum+=f[j].value;
        }
    }
    int total=0;
    for(int j=0;j<K;j++) total+=price(f[j].x,f[j].witness);
    if(total>limit) {
        cerr<<"witness failure: "<<total<<" > "<<limit<<" on";
        for(auto e:x) cerr<<' '<<e;
        cerr<<endl; abort();
    }
}
// The scan above is just a source of potential indices. All numerical
// comparisons and their RHS here use the original representative masks.
void check() {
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
                            verify<4>({x&y,x&~y,y&~x,x|y},lim);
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
                    verify<2>({x&y,x|y},ri+cost(u));
                });
    }
    assert(pairs==86352154 && triples==427008);
    cout<<"Verified explicit price witnesses for "<<pairs<<" pairs and "<<triples
        <<" triples ("<<upgrades<<" searches)\n";
}
int main() {
    setup(); prepare(); check();
}

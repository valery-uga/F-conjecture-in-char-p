// Center-pair check on projections of the 52-mark power curve.
// Build with c++ -O3 -std=c++17 verify.cpp -o verify (no -DNDEBUG).
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using Mask = uint64_t;
static Mask bit(int i) { return Mask(1) << i; }
static int pc(Mask s) { return __builtin_popcountll(s); }

// x + y u is encoded by x + 5y, for 0 <= x,y < 5 and u^2 = 2.
int sumF(int a,int b) { return (a+b)%5 + 5*((a/5+b/5)%5); }
int mulF(int a,int b) {
    int x=a%5,y=a/5,r=b%5,s=b/5;
    return (x*r+2*y*s)%5 + 5*((x*s+y*r)%5);
}
int negF(int a) { return mulF(4,a); }
int powF(int a,int k) { int x=1; while(k--) x=mulF(x,a); return x; }
int invF(int a) { assert(a); return powF(a,23); }
int chi(int a) { int x=powF(a,12); assert(x==0 || x==1 || x==4); return x==4?-1:x; }

vector<int> labels;
int slot[52],weight,full;
Mask V=0,special=0;
int w(Mask x) { return weight*(pc(x)+pc(x&special)); }
int w0(Mask x) { int t=w(x); return min(t,full-t); }
struct Perm {
    array<int,52> image;
    Mask operator()(Mask s) const {
        Mask t=0;
        for(;s;s&=s-1) t|=bit(image[__builtin_ctzll(s)]);
        return t;
    }
};
vector<Perm> G;
Mask blocks[52]{},pairs[26]{};

void geometry(istream& in) {
    int k; in>>k;
    set<int> omitted;
    for(int i=0;i<k;i++) {
        int x; in>>x;
        assert(0<=x && x<52 && !omitted.count(x^1));
        assert(omitted.insert(x).second);
    }
    in>>weight; assert(weight>0);
    for(int x=0;x<52;x++) {
        slot[x]=-1;
        if(omitted.count(x)) continue;
        slot[x]=int(labels.size()); labels.push_back(x);
        Mask v=bit(slot[x]);
        if(omitted.count(x^1)) special|=v;
        pairs[x/2]|=v;
        V|=v;
        for(int z=0;z<26;z++) {
            int j=x/2;
            if(z==j) continue;
            int sign=(z==25 || j==25)?1:chi(sumF(z,negF(j)));
            int phase=(sign<0)^(x&1);
            blocks[2*z+phase]|=v;
        }
    }
    full=w(V); assert(full==52*weight);
    for(Mask X:blocks) assert(2<=pc(X) && 2<=pc(V^X));

    // Every projectivity is represented by exactly one matrix with first
    // nonzero coefficient 1. Try both common signs and both conjugations.
    for(int a:{0,1}) for(int b=0;b<25;b++) {
        if(!a && b!=1) continue;
        for(int c=0;c<25;c++) for(int d=0;d<25;d++) {
            if(mulF(a,d)==mulF(b,c)) continue;
            for(int frob:{1,5}) for(int flip:{0,1}) {
                Perm g{}; bool good=true;
                for(int x:labels) {
                    int j=x/2;
                    int t=j==25?0:1, u=j==25?1:negF(powF(j,frob));
                    int p=sumF(mulF(t,a),mulF(u,c));
                    int q=sumF(mulF(t,b),mulF(u,d));
                    int dest=p?negF(mulF(q,invF(p))):25;
                    int eps=(x&1)^flip^(chi(p?p:q)<0);
                    int y=slot[2*dest+eps];
                    if(y<0) { good=false; break; }
                    g.image[slot[x]]=y;
                }
                if(good) G.push_back(g);
            }
        }
    }
    assert(!G.empty());
    set<Mask> all(begin(blocks),end(blocks));
    for(const auto& g:G) {
        assert(g(V)==V && g(special)==special);
        for(Mask b:blocks) assert(all.count(g(b)));
    }
    cout<<"labels "<<labels.size()<<", group "<<G.size()<<", full weight "<<full<<'\n';
}

struct Family {
    int radius; Mask x; vector<Mask> orbit;
};
vector<Family> centers;
// Compress up to twelve of the double-weight coordinates. If the total
// distance is at most d times the basic weight, their codes differ in at
// most floor(d/2) bits. This permits a short list of exact comparisons.
int bits=0, bucket_count;
Mask flips[4096]{};
int key_table[7][256]{};
vector<int> differences[13];
void init_index() {
    for(Mask m=special;m && bits<12;m&=m-1,++bits) {
        int pos=__builtin_ctzll(m);
        for(int j=0;j<(1<<bits);j++) flips[j+(1<<bits)]=flips[j]|bit(pos);
        for(int j=0;j<256;j++) if(j>>(pos%8)&1)
            key_table[pos/8][j]|=1<<bits;
    }
    bucket_count=1<<bits;
    for(int u=0;u<bucket_count;u++) differences[pc(u)].push_back(u);
}
int key(Mask x) {
    int k=0;
    for(int i=0;i<7;i++,x>>=8) k|=key_table[i][x&255];
    return k;
}
// Pack an orbit element and its family index together. The constructor
// checks that the high bits suffice for the index.
struct Entry {
    Mask packed;
    Entry():packed(0){}
    Entry(Mask x,int i):packed(x|(Mask(i)<<labels.size())) {
        assert(mask()==x && family()==i);
    }
    Mask mask()const {return packed&V;}
    int family()const {return int(packed>>labels.size());}
};
// A bucket index covers one band of consecutive radii. Its stored
// radius is a lower bound. Always test an entry at its exact radius.
struct Index {
    int radius, width, first, last;
    vector<Entry> items;
    vector<int> offset;
    void append(int i) {
        for(Mask x:centers[i].orbit) items.push_back({x,i});
        last=i;
    }
    void prepare() {
        if(bits<5 || items.size()<800) return;
        offset.assign(bucket_count+1,0);
        for(auto e:items) ++offset[key(e.mask())+1];
        partial_sum(offset.begin(),offset.end(),offset.begin());
        auto next=offset;
        vector<Entry> sorted(items.size());
        for(auto e:items) sorted[next[key(e.mask())]++]=e;
        items.swap(sorted);
        for(int k=0;k<bucket_count;k++)
            sort(items.begin()+offset[k],items.begin()+offset[k+1],
                 [](Entry a,Entry b){ return a.mask()<b.mask(); });
    }
    // Enumerate entries of index at least lo within distance d (in units
    // of basic weight) of x or its complement, reporting the orientation.
    template<class F> void near(Mask x,int lo,int d,F visit) const {
        if(d<0 || lo>last) return;
        if(offset.empty() || d>=bits-2 || (d>=6 && items.size()<4500)) {
            for(auto e:items) if(e.family()>=lo) {
                int dist=w(e.mask()^x);
                if(dist<=d*weight) visit(e,false,dist);
                if(full-dist<=d*weight) visit(e,true,full-dist);
            }
            return;
        }
        int code=key(x);
        for(int h=0;2*h<=d;h++) for(int diff:differences[h]) {
            int a=code^diff, b=a^(bucket_count-1);
            if(2*h==d) {
                // All distance has been spent on the selected bits.
                auto exact=[&](int bucket, Mask wanted, bool reverse) {
                    auto end=items.begin()+offset[bucket+1];
                    auto it=lower_bound(items.begin()+offset[bucket],end,wanted,
                                [](Entry e, Mask x){ return e.mask()<x; });
                    for(;it!=end && it->mask()==wanted;++it)
                        if(it->family()>=lo) visit(*it,reverse,d*weight);
                };
                exact(a,x^flips[diff],false);
                exact(b,V^x^flips[diff],true);
                continue;
            }
            for(int j=offset[a];j<offset[a+1];j++) if(items[j].family()>=lo) {
                Mask y=items[j].mask(); int dist=w(x^y);
                if(dist<=d*weight) visit(items[j],false,dist);
            }
            for(int j=offset[b];j<offset[b+1];j++) if(items[j].family()>=lo) {
                Mask y=items[j].mask(); int dist=full-w(x^y);
                if(dist<=d*weight) visit(items[j],true,dist);
            }
        }
    }
};
vector<Index> by_radius,by_width;
vector<uint64_t> prefix{0};
void prepare() {
    init_index();
    map<pair<int,int>,int> index;
    for(int i=0;i<(int)centers.size();i++) {
        int r=centers[i].radius, width=w0(centers[i].x);
        if(by_radius.empty() || (by_radius.back().radius-1)/weight!=(r-1)/weight)
            by_radius.push_back({r,0,i,i});
        by_radius.back().append(i);
        auto p=make_pair((r-1)/weight,width);
        if(!index.count(p)) {
            index[p]=int(by_width.size());
            by_width.push_back({r,width,i,i});
        }
        by_width[index.at(p)].append(i);
        prefix.push_back(prefix.back()+centers[i].orbit.size());
    }
    for(auto& g:by_radius) g.prepare();
    for(auto& g:by_width) g.prepare();
}
// Optional cache reduction for small groups. Since both weights and
// the center list are invariant, a mask and every translate or complement
// have the same value. Store the least one as their common key.
struct Translate {
    Mask table[7][256]{};
    explicit Translate(const Perm& g) {
        for(int i=0;i<7;i++) for(int t=0;t<256;t++)
            table[i][t]=g((Mask(t)<<(8*i))&V);
    }
    Mask operator()(Mask x)const {
        Mask z=0;
        for(int i=0;i<7;i++,x>>=8) z|=table[i][x&255];
        return z;
    }
};
vector<Translate> translates;
unordered_map<Mask,int> direct,cache;
Mask canonical(Mask x) {
    Mask a=min(x,V^x);
    for(auto& g:translates) {
        Mask y=g(x);
        a=min(a,min(y,V^y));
    }
    return a;
}
void init_cache() {
    if(G.size()>48) return;
    for(auto& g:G) translates.emplace_back(g);
    for(auto& c:centers) direct.emplace(canonical(c.x),c.radius);
}
int value(Mask x) {
    int width=w0(x),h=width;
    if(h<=by_width.front().radius) return h;
    x=canonical(x);
    auto it=cache.find(x); if(it!=cache.end()) return it->second;
    auto known=direct.find(x);
    if(known!=direct.end()) h=min(h,known->second);
    for(const auto& g:by_width) {
        if(g.radius>=h) break;
        if(g.radius+abs(g.width-width)>=h) continue;
        g.near(x,0,(h-1-g.radius)/weight,[&](Entry e,bool,int d) {
            h=min(h,centers[e.family()].radius+d);
        });
    }
    if(cache.size()<2000000) cache.emplace(x,h);
    return h;
}
void read_centers(istream& in) {
    Mask x; int r,n;
    size_t total=0;
    while(in>>x>>r>>n) {
        assert(x && (x&~V)==0 && x!=V && r>0);
        set<Mask> orb;
        for(const auto& g:G) orb.insert(g(x));
        assert(int(orb.size())==n);
        centers.push_back({r,x,{orb.begin(),orb.end()}});
        total+=n;
    }
    assert(in.eof() && !centers.empty());
    stable_sort(centers.begin(),centers.end(),[](const Family& a,const Family& b) {
        return a.radius<b.radius;
    });
    cout<<centers.size()<<" families, "<<total<<" centers before complements\n";
}

// First try ordinary weights and a single stored entry for each flag.
// All are upper bounds for h. Search the whole envelope only as needed.
int bound(Mask x) {
    int h=w0(x);
    if(h<=by_width.front().radius || direct.empty()) return h;
    auto it=direct.find(canonical(x));
    return it==direct.end()?h:min(h,it->second);
}
struct Stats {
    uint64_t candidates=0, tested=0, immediate=0;
    void check(Mask x,Mask y,Mask z,int r) {
        int d=w(x^y^z);
        if(d+r>=full) return;
        ++tested;
        array<Mask,4> f{x&y,x|y,x&~y,y&~x};
        int m=2;
        if(z==V) {f[0]=f[2];f[1]=f[3];}
        else if(z!=0) {m=4;r+=d;}
        int cost=0,h[4]{};
        for(int j=0;j<m;j++) {h[j]=bound(f[j]);cost+=h[j];}
        if(cost<=r) {++immediate;return;}
        if(h[0]<h[1]) {swap(h[0],h[1]);swap(f[0],f[1]);}
        for(int j=0;j<m && cost>r;j++)
            if(h[j]>by_width.front().radius) cost+=value(f[j])-h[j];
        if(cost>r) {
            cerr<<"Failed centers "<<x<<' '<<y<<' '<<z<<", cost "<<cost<<", limit "<<r<<'\n';
            exit(1);
        }
    }
    void print(const char* name) const {
        cout<<name<<" candidates "<<candidates<<", tested "<<tested<<", immediate "<<immediate<<'\n';
    }
};
int end_index(int budget) {
    return int(lower_bound(centers.begin(),centers.end(),budget,
                 [](const Family& f,int t){return f.radius<t;})-centers.begin());
}
void check() {
    Stats two,three; int l=centers.size();
    for(int i=0;i<l;i++) {
#ifdef TRACE
        if(!(i%10000))cerr<<"family "<<i<<" cache "<<cache.size()<<" tested "<<two.tested<<" cpu "<<double(clock())/CLOCKS_PER_SEC<<endl;
#endif
        const auto& a=centers[i];
        int end=end_index(full-a.radius);
        if(end<=i) break;
        two.candidates+=2*(prefix[end]-prefix[i]);
        for(const auto& g:by_radius) {
            if(g.last<i) continue;
            int r=a.radius+g.radius;
            if(r>=full) break;
            g.near(a.x,i,(full-1-r)/weight,[&](Entry e,bool reverse,int) {
                two.check(a.x,e.mask(),reverse?V:0,a.radius+centers[e.family()].radius);
            });
        }
        for(int j=i;j<l;j++) {
            const auto& b=centers[j];
            if(a.radius+2*b.radius>=full) break;
            end=end_index(full-a.radius-b.radius);
            three.candidates+=2*b.orbit.size()*(prefix[end]-prefix[j]);
            for(const auto& g:by_radius) {
                if(g.last<j) continue;
                int r=a.radius+b.radius+g.radius;
                if(r>=full) break;
                for(Mask y:b.orbit)
                    g.near(a.x^y,j,(full-1-r)/weight,[&](Entry e,bool reverse,int) {
                        three.check(a.x,y,reverse?(V^e.mask()):e.mask(),
                                    a.radius+b.radius+centers[e.family()].radius);
                    });
            }
        }
    }
    two.print("two"); three.print("three");
    int neg=0,pos=0;
    map<pair<int,int>,int> prices;
    for(Mask b:blocks) {
        pos+=value(b); ++prices[{w(b)/weight,value(b)}];
    }
    for(auto [pair,count]:prices) cout<<"block weight "<<pair.first<<" value "<<pair.second<<" count "<<count<<'\n';
    for(Mask p:pairs) if(pc(p)==2) { assert(value(p)==2*weight); pos+=12*value(p); }
    for(int x:labels) {
        Mask y=bit(slot[x]);
        assert(value(y)==w(y)); neg+=((special&y)?13:25)*value(y);
    }
    cout<<"boundary "<<pos<<", cotangent "<<neg<<", degree "<<pos-neg<<'\n';
    assert(pos<neg);
}

int main(int argc,char** argv) {
    assert(argc==2);
    ifstream in(argv[1]); assert(in);
    geometry(in);
    read_centers(in);
    prepare();
    init_cache();
    check();
}

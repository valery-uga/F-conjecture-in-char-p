// Coverage check for FP.Five.Test.Triple.Raw.Coverage, which yields
// FP.Five.Test.Triple.Book.Covers by the theorem Raw.covers.
// Compile and run from lean, using the same construction of the signed
// orbits and XOR buckets as five_witness.cpp.
//
// { sed '/^void check()/,$d' five_witness.cpp; cat five_triple_check.cpp; } | c++ -std=c++17 -O3 -UNDEBUG -x c++ - -o /tmp/five_triple_check
// /tmp/five_triple_check
//
// The optional --emit mode prints a replacement hex literal for Book.data.
// Rebuild FiveTripleBook.lean after any such change. The kernel checks
// the prices in that book independently of the generation process.
#include <map>

using Key = pair<Word,Word>;
using Book = map<Key,int>;
array<uint64_t,4> kept{};
uint64_t initialTriples=0;

int nearUnits(Word x,Word y) {
    int d=units(x^y);
    return min(d,52-d);
}

Book surviving() {
    Book required;
    const int n=radius.size();
    for(int i=0;i<n && 3*radius[i]<full;i++) {
        Word x=base[i];
        int a=radius[i];
        for(int j=i;j<n && a+2*radius[j]<full;j++) {
            int b=radius[j];
            for(Id q:orbit[j]) {
                Word y=mask(q);
                for(int k=(b-1)/c;k<bands && by[k].lo+a+b<full;k++) {
                    for(int d=0;d<2;d++) {
                        by[k].scan(x^y^(d?universe:0),full-1-a-b,j,
                          [&](Id r,Word,int value) {
                            ++triples;
                            Word z=mask(r^(d?opposite:0));
                            int e=cost(r),t=a+b+value;
                            assert(t==a+b+e+c*units(x^y^z) && t<full);
                            if(r/24<24) ++initialTriples;
                            if(!(x&y) || !(x&~y) || !(y&~x) || !(universe^(x|y)))return;
                            ++kept[0];
                            if(a+b+c*nearUnits(x,y)<=t)return;
                            ++kept[1];
                            if(a+e+c*nearUnits(x,z)<=t)return;
                            ++kept[2];
                            if(b+e+c*nearUnits(y,z)<=t)return;
                            ++kept[3];
                            assert(r/24>=24);
                            auto it=required.emplace(Key{x,y},t).first;
                            it->second=min(it->second,t);
                        });
                    }
                }
            }
        }
    }
    return required;
}

// Check the actual input literal, including the four prices. Group
// duplicate (x,y) queries by the smallest threshold they require.
void checkBook(const Book& required) {
    ifstream src("FiveTripleBook.lean");
    string line,digits;
    while(getline(src,line)) {
        if(line.find("def data : ")==0) {
            digits=line.substr(line.find("0x")+2);
            break;
        }
    }
    assert(digits.size()<=1055*49 && !digits.empty());
    reverse(digits.begin(),digits.end());
    digits.resize(1055*49,'0');
    int pos=0;
    auto read=[&](int bits) {
        Word u=0;
        for(int i=0;i<bits;i++,pos++) {
            int v=digits[pos/4];
            assert((v>='0' && v<='9') || (v>='a' && v<='f'));
            v=v<='9'?v-'0':v-'a'+10;
            u|=Word((v>>(pos%4))&1)<<i;
        }
        return u;
    };
    Book found;
    for(int l=0;l<1055;l++) {
        Word x=read(40),y=read(40);
        int t=read(16),sum=0;
        for(Word f:{x&y,x&~y,y&~x,x|y}) {
            Word v=read(25);
            Id id=(v/48==0)?none:24*((v/48-1)%480070)+((v/2)%24);
            sum+=price(f,id^((v&1)?opposite:0));
        }
        assert(sum<=t);
        assert(found.emplace(Key{x,y},t).second);
    }
    for(auto& e:required) {
        auto it=found.find(e.first);
        assert(it!=found.end() && it->second<=e.second);
    }
}

void emitBook(const Book& required) {
    string digits;
    int pos=0;
    auto add=[&](Word x,int size) {
        assert(x<(1ULL<<size));
        for(int i=0;i<size;i++,pos++) {
            if(!(pos%4)) digits.push_back(0);
            digits.back()|=((x>>i)&1)<<(pos%4);
        }
    };
    for(auto& e:required) {
        auto [x,y]=e.first;
        add(x,40);add(y,40);add(e.second,16);
        int sum=0;
        for(Word f:{x&y,x&~y,y&~x,x|y}) {
            Flag a{};
            a.reset(f); a.improve();
            Id u=a.witness&none;
            add(2*(u==none ? none%24 : u+24)+(a.witness>>31),25);
            sum+=price(f,a.witness);
        }
        assert(sum<=e.second);
    }
    while(digits.size()>1 && digits.back()==0)digits.pop_back();
    cout<<"0x";
    for(auto i=digits.rbegin();i!=digits.rend();i++)cout<<"0123456789abcdef"[int(*i)];
    cout<<endl;
}

int main(int argc,char** argv) {
    assert(argc==1 || (argc==2 && string(argv[1])=="--emit"));
    setup(); prepare();
    auto required=surviving();
    assert(triples==427008 && required.size()==1055);
    assert(initialTriples==16767 && kept[0]==244380 && kept[1]==32268 && kept[2]==9199 && kept[3]==3392);
    cerr<<"Triples "<<triples<<", including "<<initialTriples<<" with k < 24, after successive cuts";
    for(auto a:kept)cerr<<" "<<a;
    cerr<<", distinct first pairs "<<required.size()<<"\n";
    if(argc==2)emitBook(required);
    else {
        checkBook(required);
        cout<<"All surviving triples are covered by FiveTripleBook.lean\n";
    }
}

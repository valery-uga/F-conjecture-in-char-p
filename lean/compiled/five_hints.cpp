// Generate candidate indices for the Lean pair sweep.
// { sed '/^void check()/,$d' five_witness.cpp; cat compiled/five_hints.cpp; } | c++ -O3 -std=c++17 -UNDEBUG -x c++ - -o /tmp/five_hints
// /tmp/five_hints
int main() {
    setup(); prepare();
    unordered_map<Word,Id> dict;
    dict.reserve(2500000);
    for (int i=0; i<395589; ++i) {
        if (i==100 || i==600 || i==2000 || i%20000==0)
            cerr<<i<<" "<<pairs<<" "<<dict.size()<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
        Word x=base[i];
        int a=radius[i];
        for(int k=(a-1)/c;k<bands && a+by[k].lo+2*c<full;k++)
        for(int d=0;d<2;d++)
            by[k].scan(x^(d?universe:0),full-1-a,i,[&](Id u,Word,int) {
                Word y=mask(u^(d?opposite:0));
                if ((x&y)==x || (x&y)==y) return;
                int b=cost(u), lim=a+b;
                ++pairs;
                Flag f[2]{};
                f[0].reset(x&y); f[1].reset(x|y);
                if(f[0].value+f[1].value>lim) {
                    int s=f[1].value>f[0].value;
                    f[s].improve();
                    if(f[0].value+f[1].value>lim) f[1-s].improve();
                }
                assert(f[0].value+f[1].value<=lim);
                for(int z=0;z<2;z++){
                    Id j=f[z].witness;
                    if((j&none)==none)continue;
                    Word w=f[z].x;
                    if(w>universe/2){w^=universe;j^=opposite;}
                    auto [it,add]=dict.emplace(w,j);
                    if(!add && price(w,it->second)>price(w,j)) it->second=j;
                }
            });
    }
    vector<Word> result;
    for(auto [w,j]:dict)result.push_back((w<<25)|((j&opposite)?(1<<24):0)|(j&none));
    sort(result.begin(),result.end());
    ofstream out("compiled/five_hints.bin",ios::binary);
    out.write((char*)result.data(),result.size()*8);
    cerr<<pairs<<" pairs, "<<result.size()<<" flags."<<endl;
}

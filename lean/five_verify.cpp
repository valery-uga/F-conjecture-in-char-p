// Input for five_verify.py. The Python driver supplies the witness search
// routines from five_witness.cpp, with assertions enabled.
int main(int argc, char **argv) {
    setup(); prepare();
    assert(argc==5);
    const int a=atoi(argv[1]), b0=atoi(argv[2]);
    const int m=atoi(argv[3]), n=atoi(argv[4]);
    for(int j=b0;j<b0+n;++j) for(int g=0;g<24;++g) for(int b=0;b<2;++b)
        cout << (images[j][g] ^ (b?universe:0)) + (Word(radius[j])<<40) << '\n';
    for(int i=a;i<a+m;++i) for(int j=b0;j<b0+n;++j)
    for(int g=0;g<24;++g) for(int b=0;b<2;++b) {
        Word x=base[i],y=images[j][g] ^ (b?universe:0);
        int lim=radius[i]+radius[j];
        Flag f[2]{};
        f[0].reset(x&y);f[1].reset(x|y);
        if(f[0].value+f[1].value>lim) {
            int s = f[1].value > f[0].value;
            f[s].improve();
            if(f[0].value+f[1].value>lim) f[1-s].improve();
        }
        assert(price(x&y,f[0].witness)+price(x|y,f[1].witness)<=lim);
        cout << f[0].witness << " " << f[1].witness << '\n';
    }
}

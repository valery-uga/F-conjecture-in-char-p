// The driver in five_verify_row.py prepends the witness search primitives
// from five_witness.cpp. Only the occupied lanes are reported. All missing
// entries will receive the empty-set bound in the Lean calculation.
int main(int argc, char **argv) {
    assert(argc==4);
    setup();prepare();
    const Id i=atoi(argv[1]), g=atoi(argv[2]), b=atoi(argv[3]);
    assert(i<480070 && g<24 && b<2);
    const Word x=mask((i*24+g)^(b?opposite:0));
    cout<<x<<"\n";
    for(Id j=0;j<base.size();j++) {
        Word y=base[j];
        int lim=radius[i]+radius[j];
        if (lim+c*units(x^y)>=full) continue;
        Flag f[2]{};
        f[0].reset(x&y);f[1].reset(x|y);
        if(f[0].value+f[1].value>lim) {
            int s=f[1].value>f[0].value;
            f[s].improve();
            if(f[0].value+f[1].value>lim) f[1-s].improve();
        }
        assert(price(x&y,f[0].witness)+price(x|y,f[1].witness)<=lim);
        for(int k=0;k<2;k++){
            Id id=f[k].witness^(k?opposite:0);
            if(id==none) continue;
            Word entry=mask(id)+(Word(cost(id))<<40);
            cout<<j+k*480070<<" "<<id<<" "<<entry<<"\n";
        }
    }
}

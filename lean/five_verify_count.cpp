// Count coverage of FiveVerifyProved.lean under the filters used in
// five_test_profile.cpp. This profile is independent of the kernel proof.
// Compile the same setup and price bound, then append this driver:
//   { sed '/^void check()/,$d' five_witness.cpp; sed '/^void profile()/,$d' five_test_profile.cpp; cat five_verify_count.cpp; } | c++ -std=c++17 -O3 -UNDEBUG -x c++ - -o /tmp/five_count
//   /tmp/five_count
int main() {
    setup();
    loadBlocks();
    uint64_t raw=0,unique=0,active=0,residual=0;
    for (Id i=0;i<72;i++) {
        Word x=base[i];
        int a=radius[i];
        Id end=(i==0 || i==26 || i==28)?480070:216;
        for (Id j=i;j<end;j++) {
            raw+=48;
            int b=radius[j];
            for (Id v:orbit[j]) for (int e=0;e<2;e++) {
                ++unique;
                Word y=mask(v^(e?opposite:0));
                int distance=c*units(x^y);
                if(a+b+distance>=full) continue;
                ++active;
                if((x&y)==x || (x&y)==y || a+distance<=b) continue;
                int p=units(x),q=units(y);
                if(c*min(p,52-p)<=a || c*min(q,52-q)<=b) continue;
                if(a+b+2*c+c*abs(p-q)>=full) continue;
                int w=units(x&~y),z=units(y&~x);
                if(priceBound(x&y,a,b,w,z)+priceBound(universe^(x|y),a,b,z,w)<=a+b) continue;
                ++residual;
            }
        }
    }
    assert(raw==69722784 && residual==1857422);
    cout<<raw<<" raw cases, "<<unique<<" distinct images, "<<active
        <<" eligible pairs and "<<residual<<" pairs in the previous residual range.\n";
    cout<<"At most "<<29138281-residual<<" pair cases remain in this profile.\n";
}

// Untrusted orbit-routing hints for the reduced pair lists.
// Run after the external enumeration producing .lake/three-pairs.txt.
#define FP_THREE_NO_MAIN
#include "three_test_routes.cpp"
int main() {
    read("../p3/weights.txt");
    std::ifstream data(".lake/three-pairs.txt");
    using Targets = std::array<Mask,7>;
    std::vector<Targets> lists;
    Mask x,y;
    while(data >> x >> y){
        require(x<=all && y<=all,"bad pair");
        lists.push_back({x,y,x^y,x&y,x&~y,y&~x,x|y});
    }
    require(lists.size()==7820 && data.eof(),"bad pair data");
    std::vector<Row> by(all+1);
    for(auto r:entries)for(Row g=0;g<group.size();g++)by[group[g](r.x)]=g;
    int power[27]={},a=1;
    for(int j=0;j<26;j++){power[a]=j;a=prod(a,3);}
    for(int j=0;j<7;++j){
        Plan plan{};
        Order source(N);
        for(int i=0;i<(int)lists.size();++i){
            Mask target=lists[i][j];
            source[i]=owner[target];
            int g=by[target], k=g%3, b=(g/3)%27, l=power[g/81+1];
            for(int h=0;h<3;h++,b/=3) if(b%3) mark(plan[78+h*2+b%3-1],i);
            for(int h=0;h<5;h++)if(l&(1<<h))mark(plan[84+h],i);
            if(k)mark(plan[89+k-1],i);
        }
        routing(source,plan);
        std::string path=".lake/three-pairs-"+std::to_string(j)+".bin";
        std::ofstream part(path,std::ios::binary);
        part.write(reinterpret_cast<const char*>(&plan),sizeof(plan));
        require(bool(part),"failed to write pair routes");
    }
    std::cout<<"Wrote seven sets of routing hints for "<<lists.size()<<" mask pairs.\n";
    return 0;
}

#include "ordered.hpp"

int main(int argc, char **argv){
    int n,m;
    if(!(cin>>n>>m)||n<30||n>59||m!=100*n*n) return 1;
    vector<Row> rows(m);
    for(auto &r:rows){
        r.x.resize(9);
        Mask known=0;
        for(int &x:r.x){
            if(!(cin>>x)||x<0||x>=n||(known&bit(x))) return 1;
            known|=bit(x);
        }
        r.y=0;
    }
    int pin=argc>1?stoi(argv[1]):0;
    if(pin<0||pin>=n) return 1;
    for(int width:{5,4}){
        auto rules=build(rows,pin,width);
        int cap=argc>2?stoi(argv[2]):4;
        if(cap!=3 && cap!=4) return 1;
        auto seed=seed_for(rules,n,pin,cap);
        cout<<n<<" pin "<<pin<<" width "<<width<<" shared "<<rules.size()-m;
        if(seed) cout<<" seed_size "<<weight(seed)<<" mask "<<seed<<endl;
        else cout<<" no_plan_through_"<<(cap==4?"four":"three")<<endl;
    }
}

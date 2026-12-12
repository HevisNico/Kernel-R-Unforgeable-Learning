#include "ordered.hpp"

int main(int argc,char **argv){
    init();
    int n,m;
    if(!(cin>>n>>m) || n<30 || n>59 || m!=100*n*n) return 1;
    vector<Row> rows(m);
    for(Row &r:rows){
        Mask set=0;
        r.x.resize(9);
        for(int &x:r.x){
            if(!(cin>>x)||x<0||x>=n||(set&bit(x))) return 1;
            set|=bit(x);
        }
        if(!(cin>>r.y)||r.y<0||r.y>=60) return 1;
    }
    cin>>ws;
    if(!cin.eof()) return 1;
    int cap=argc>1?stoi(argv[1]):3;
    if(cap<1||cap>4) return 1;
    int only=argc>2?stoi(argv[2]):-1;
    if(only < -1 || only>=n) return 1;
    int count=0,missing=0;
    for(int p=0;p<n;p++){
        if(only>=0 && only!=p) continue;
        auto rules=build(rows,p,5);
        Mask seed=seed_for(rules,n,p,min(cap,3));
        if(!seed){
            rules.clear();
            rules.shrink_to_fit();
            rules=build(rows,p,4);
            seed=seed_for(rules,n,p,cap);
        }
        if(!seed){cout<<"open "<<p<<endl;missing++;continue;}
        auto plan=schedule(rules,n,p,seed);
        cout<<"plan "<<p<<" "<<seed<<'\n';
        for(const auto &step:plan){
            cout<<"step "<<step.target;
            for(int x:step.src) cout<<" "<<x;
            cout<<'\n';
        }
        Word z(n);
        int trials=1,found=0;
        for(int t=0;t<weight(seed);t++) trials*=59;
        for(int a=0;a<trials;a++){
            int u=a;
            for(Mask s=seed;s;s&=s-1){z[low(s)]=1+u%59;u/=59;}
            bool good=true;
            for(auto &step:plan){
                int g=0;
                for(int t:step.rhs){
                    int v=abs(t);
                    int letter=v>=100 ? v-100 : z[v-1];
                    g=mul[g][t>0 ? letter : inv[letter]];
                }
                z[step.target]=g;
                if(!g){good=false;break;}
            }
            if(good&&valid(rows,z)){
                cout<<"word";
                for(int x:z) cout<<" "<<x;
                cout<<endl;
                found++;count++;
            }
        }
        cout<<"pin "<<p<<" seed "<<seed<<" guesses "<<trials<<" solutions "<<found<<endl;
    }
    if(only>=0) cout<<"restricted "<<only<<" ";
    cout<<"total "<<count<<" unresolved "<<missing<<endl;
    return missing?2:0;
}

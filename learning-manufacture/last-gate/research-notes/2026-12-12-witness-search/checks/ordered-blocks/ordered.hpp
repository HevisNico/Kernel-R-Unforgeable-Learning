#pragma once
#include <cstdlib>
#include <string>
// Public-only finite solver. C++17, GNU or Clang builtins for bit masks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Word=vector<int>;
using Perm=array<int,5>;
int mul[60][60], inv[60];
Mask bit(int x){return Mask(1)<<x;}
int weight(Mask m){return __builtin_popcountll(m);}
int low(Mask m){return __builtin_ctzll(m);}
void init(){
    map<Perm,int> id;
    Perm a{0,1,2,3,4};
    do{
        int parity=0;
        for(int i=0;i<5;i++) for(int j=0;j<i;j++) parity ^= a[i]<a[j];
        if(!parity) id[a]=int(id.size());
    }while(next_permutation(a.begin(),a.end()));
    for(auto &[p,i]:id) for(auto &[q,j]:id){
        Perm r;
        for(int k=0;k<5;k++) r[k]=p[q[k]];
        mul[i][j]=id.at(r);
        if(!mul[i][j]) inv[i]=j;
    }
}
struct Row{Word x; int y;};
// A signed symbol denotes a variable (one based) or a known product (100+g).
struct Rule{
    Word expr;
    array<int,5> src;
    Mask vars=0, repeated=0;
    Rule(Word e,int i,int p=-1,int j=-1,int q=-1,int k=0):expr(move(e)),src{i,p,j,q,k}{
        for(int t:expr) if(abs(t)<100){
            Mask b=bit(abs(t)-1);
            repeated|=vars&b;
            vars|=b;
        }
    }
};
void append(Word &w,const Word &x,int i,int j,bool inverse){
    if(inverse) while(j>i) w.push_back(-1-x[--j]);
    else while(i<j) w.push_back(1+x[i++]);
}
vector<Rule> build(const vector<Row>& input,int pin,int width){
    auto rows=input;
    vector<Rule> rules;
    // Remove the hypothesized identity. Compare equal windows,
    // extending right, and only use the leftmost window of each common run.
    struct Slot{int row, start, prev;};
    unordered_map<Mask,int> head;
    vector<Slot> slots(1);
    head.reserve(rows.size()*5);
    for(int i=0;i<(int)rows.size();i++){
        auto &a=rows[i];
        a.x.erase(remove(a.x.begin(),a.x.end(),pin),a.x.end());
        int r=a.x.size();
        for(int p=0;p+width<=r;p++){
            Mask key=0;
            for(int t=p;t<p+width;t++) key=(key<<6)|a.x[t];
            int &first=head[key];
            for(int j=first;j;j=slots[j].prev){
                auto &b=rows[slots[j].row];
                int q=slots[j].start, s=b.x.size();
                if(p&&q&&a.x[p-1]==b.x[q-1]) continue;
                int k=width;
                while(p+k<r&&q+k<s&&a.x[p+k]==b.x[q+k]) k++;
                // L^-1 y R^-1 R' (y')^-1 L' = e.
                Word w;
                append(w,a.x,0,p,true);
                w.push_back(100+a.y);
                append(w,a.x,p+k,r,true);
                append(w,b.x,q+k,s,false);
                w.push_back(-100-b.y);
                append(w,b.x,0,q,false);
                rules.emplace_back(move(w),i,p,slots[j].row,q,k);
            }
            slots.push_back({i,p,first});
            first=int(slots.size()-1);
        }
        Word w;
        append(w,a.x,0,r,false);
        w.push_back(-100-a.y);
        rules.emplace_back(move(w),i);
    }
    return rules;
}
struct Step{int target; Word rhs; array<int,5> src;};
vector<Step> schedule(const vector<Rule>& rules,int n,int pin,Mask seed){
    vector<Step> plan;
    Mask known=seed|bit(pin);
    while(weight(known)<n){
        Mask old=known;
        for(auto &r:rules){
            Mask left=r.vars&~known;
            if(weight(left)!=1 || (left&r.repeated)) continue;
            int x=low(left);
            auto &a=r.expr;
            int p=0;
            while(abs(a[p])!=x+1) p++;
            // A x B = e gives x = A^-1 B^-1. A x^-1 B = e gives x = B A.
            Word rhs;
            if(a[p]>0){
                for(int j=p-1;j>=0;j--) rhs.push_back(-a[j]);
                for(int j=int(a.size())-1;j>p;j--) rhs.push_back(-a[j]);
            }else{
                rhs.insert(rhs.end(),a.begin()+p+1,a.end());
                rhs.insert(rhs.end(),a.begin(),a.begin()+p);
            }
            plan.push_back({x,move(rhs),r.src});
            known|=left;
        }
        if(known==old) return {};
    }
    return plan;
}
Mask seed_for(const vector<Rule>& rules,int n,int pin,int cap){
    // Index small implications. A miss in this heuristic only causes abstention.
    unordered_map<Mask,Mask> index;
    index.reserve(rules.size()*5);
    for(auto &r:rules) if(weight(r.vars)<=8)
        for(Mask u=r.vars&~r.repeated;u;u&=u-1){
            Mask b=u&-u;
            index[r.vars^b]|=b;
        }
    for(int h=1;h<=cap;h++){
        // Gosper's iteration over subsets of weight h.
        for(Mask s=bit(h)-1;s<bit(n);){
            if(!(s&bit(pin))){
                Mask m=s;
                while(weight(m)<8){
                    Mask old=m;
                    for(Mask u=old;;u=(u-1)&old){
                        auto it=index.find(u);
                        if(it!=index.end()) m|=it->second;
                        if(!u) break;
                    }
                    if(m==old) break;
                }
                if(weight(m)>=8 && !schedule(rules,n,pin,s).empty()) return s;
            }
            Mask b=s&-s,t=s+b;
            s=t|(((s^t)>>2)/b);
        }
    }
    return 0;
}
bool valid(const vector<Row>& rows,const Word &z){
    for(auto &r:rows){
        int g=0;
        for(int x:r.x) g=mul[g][z[x]];
        if(g!=r.y) return false;
    }
    // In this size range all letters occurring at least once are frequent.
    bool seen[60]={true};
    Word group={0};
    for(size_t i=0;i<group.size();i++) for(int x:z){
        int g=mul[group[i]][x];
        if(!seen[g]){seen[g]=true;group.push_back(g);}
    }
    return group.size()==60;
}

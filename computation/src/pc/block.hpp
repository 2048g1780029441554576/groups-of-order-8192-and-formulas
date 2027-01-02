#pragma once
#include "common.hpp"
struct Cls{w mat,size;vector<w> commute;};
vector<Cls> glclasses[9];
void readgl(){
    ifstream f("work/gl");
    int n,k;w a,s;
    while(f>>n>>s>>a>>k){
        Cls c{a,s,{}};
        for(int i=0;i<k;i++){w m;f>>m;assert(inv(m,n)&&times(m,a,n)==times(a,m,n));c.commute.push_back(m);}
        assert(n==0||inv(a,n));
        glclasses[n].push_back(c);
    }
    for(int i=0;i<=8;i++){z tot=0;for(auto&c:glclasses[i])tot+=c.size;assert(tot==gl(i));}
}
struct Representative{w mat,weight;};
w blockOrder(int n,int b){return product(gl(n-b),z(1)<<(b*(n-b)));}
vector<Representative> lower(int n,int b,w a){
    assert(n>=b&&n<=8&&(!b||inv(a,b)));
    if(n==b)return {{a,1}};
    int l=n-b;
    vector<Representative> out;
    z tot=0;
    for(auto& c:glclasses[l]){
        Gauss<u,16> G;
        for(int i=0;i<b;i++)for(int j=0;j<l;j++){
            u x=col(c.mat,l,j)<<(l*i);
            for(int k=0;k<b;k++)if(col(a,b,k)>>i&1)x^=1u<<(k*l+j);
            G.add(x);
        }
        vector<u> reps={0};
        for(int i=0;i<l*b;i++)if(!G.b[i]){
            int k=reps.size();
            for(int j=0;j<k;j++)reps.push_back(reps[j]^(1u<<i));
        }
        vector<bool> seen(1u<<(l*b));
        for(auto x:reps)if(!seen[x]){
            vector<u> o={x};seen[x]=true;
            for(u i=0;i<o.size();i++)for(w m:c.commute){
                u y=0;
                for(int j=0;j<b;j++)y|=act(m,l,col(o[i],l,j))<<(l*j);
                y=G.rem(y);
                if(!seen[y]){o.push_back(y);seen[y]=true;}
            }
            w g=0;
            for(int j=0;j<b;j++)g|=w(col(a,b,j)|(col(x,l,j)<<b))<<(n*j);
            for(int j=0;j<l;j++)g|=w(col(c.mat,l,j))<<(n*(b+j)+b);
            w size=product(product(c.size,o.size()),1u<<G.rank);
            tot+=size;out.push_back({g,size});
        }
    }
    assert(tot==blockOrder(n,b));
    return out;
}
struct Diag{w g,a,c,weight;};
vector<Diag> diagonal(const Pair& p,w order){
    int r=p.r;
    auto H=p.elements();
    assert(H.size()==order);
    vector<Diag> L;
    vector<Auto> gens;
    if(H.size()<12)gens=H;
    else{
        auto [cnt,stack]=p.generators();
        assert(cnt==order);gens=move(stack);
    }
    vector<Auto> gi;
    for(auto h:gens)gi.push_back({inv(h.p,r),u(inv(h.c,2))});
    unordered_map<w,bool> seen;
    seen.reserve(H.size());
    for(auto h:H)assert(seen.emplace(h.key(r),false).second);
    w mass=0;
    for(auto h:H)if(!seen.at(h.key(r))){
        vector<Auto> orbit={h};
        seen.at(h.key(r))=true;
        for(u i=0;i<orbit.size();i++)for(u j=0;j<gens.size();j++){
            auto a=gens[j],v=orbit[i],b=gi[j];
            Auto y{times(times(a.p,v.p,r),b.p,r),u(times(times(a.c,v.c,2),b.c,2))};
            if(!seen.at(y.key(r))){seen.at(y.key(r))=true;orbit.push_back(y);}
        }
        w g=p.induced(h),a=transpose(inv(h.p,r),r);
        assert(a && (!p.b||inv(g,p.b)));
        L.push_back({g,a,h.c,orbit.size()});mass+=orbit.size();
    }
    assert(mass==order);
    return L;
}

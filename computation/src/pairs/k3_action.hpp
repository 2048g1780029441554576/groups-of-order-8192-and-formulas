#pragma once
#include "k3_quad.hpp"
struct Move{
    MatrixK g,p;
    int op;u64 w=1;
};
vector<ClassK> spare[9];
inline void getSpare(){
    ifstream f("work/k3_gl");assert(f);int d;u64 w;
    while(f>>d>>w){
        MatrixK a{};for(int j=0;j<d;j++)f>>a[j];
        inverseK(a,d);spare[d].push_back({w,a});
    }
    for(int n=0;n<=8;n++){
        U z=0;for(auto [k,g]:spare[n])z+=k;
        assert(z==gl(n));
    }
}
inline u32 opcol(int op,int i){u32 x=rotateZ(b1(i*9),op);return part(x,0)+2*part(x,1);}
inline vector<Move> activeClasses(const Pencil& p){
    vector<Move> all;
    int a=p.a;
    Form dest(p.b,p.r);
    for(int k=0;k<6;k++){
        Form src(rotateAll(p.b,k),p.r);
        if(src.key!=dest.key)continue;
        Iso test(src,dest);
        auto add=[&](auto& g,auto& h){all.push_back({g,h,k});return false;};
        test.search(0,{},add);
    }
    assert(all.size()==p.order);
    if(all.size()<20)return all;
    assert(a<=7);
    auto encode=[&](const MatrixK& g,int op){
        u64 w=op;for(int i=0;i<a;i++)w=(w<<a)|g[i];return w;
    };
    int mul[6][6];
    for(int i=0;i<6;i++)for(int j=0;j<6;j++){
        u32 v=rotateZ(rotateZ(1025,j),i);int k=0;
        while(rotateZ(1025,k)!=v){k++;assert(k<6);}
        mul[i][j]=k;
    }
    int n=all.size();
    unordered_map<u64,int> ix;ix.reserve(n*2);
    for(int i=0;i<n;i++)assert(ix.emplace(encode(all[i].g,all[i].op),i).second);
    auto prod=[&](int i,int j){
        return ix.at(encode(prodK(all[i].g,all[j].g,a),mul[all[i].op][all[j].op]));
    };
    int id=ix.at(encode(unitK(a),0));
    vector<int> gens,group{id};vector<bool> used(n);used[id]=true;
    vector<int> order(n);iota(order.begin(),order.end(),0);mt19937 rng(43);shuffle(order.begin(),order.end(),rng);
    for(int z:order)if(!used[z]){
        gens.push_back(z);
        for(int i=0;i<int(group.size());i++)for(int u:gens){
            int k=prod(u,group[i]);if(used[k])continue;
            group.push_back(k);used[k]=true;
        }
    }
    vector<int> inv;
    for(int i:gens){
        int op=0;while(mul[all[i].op][op]!=0)op++;
        inv.push_back(ix.at(encode(inverseK(all[i].g,a),op)));
    }
    vector<Move> reps;
    for(int i=0;i<n;i++)if(used[i]){
        group.clear();group.push_back(i);used[i]=false;
        for(int k=0;k<int(group.size());k++)for(int j=0;j<int(gens.size());j++){
            int t=prod(prod(gens[j],group[k]),inv[j]);
            if(used[t]){group.push_back(t);used[t]=false;}
        }
        auto x=all[i];x.w=group.size();reps.push_back(x);
    }
    return reps;
}
template<class F> void expand(const Pencil& p,int d,const vector<Move>& cls,F visit){
    int a=p.a,n=d-a;
    U sum=0;
    for(auto& m:cls)for(auto& [w,v]:spare[n]){
        SpanK<u32> sub;
        for(int j=0;j<n;j++)for(int i=0;i<a;i++){
            u32 u=m.g[i]<<(a*j);
            for(int l=0;l<n;l++)if(v[l]&b1(j))u^=b1(a*l+i);
            sub.add(u);
        }
        u32 mask=0;for(int i=0;i<a*n;i++)if(!sub.p[i])mask|=b1(i);
        U mult=U(m.w)*w*b2(sub.r);
        for(u32 val=0;val<b1(pop(mask));val++){
            u32 off=_pdep_u32(val,mask);MatrixK g=m.g;
            for(int i=0;i<n;i++)g[i+a]=(v[i]<<a)|((off>>(i*a))&(b1(a)-1));
            visit(g,m.p,m.op,mult);
            sum+=mult;
        }
    }
    assert(sum==U(p.order)*gl(n)*b2(a*n));
}
struct SystemK{
    const Ring& b;int d,D,r;u64 A[36]{};
    const Pencil& p;
    SystemK(const Ring& ring,const Pencil& k,const MatrixK& g):b(ring),d(b.d),D(b.D),r(k.r),p(k){
        for(int i=0;i<D;i++)A[i]=b.xy(g[b.x[i]],g[b.y[i]]);
    }
    vector<U> fixed(const vector<U>& sol,const MatrixK& P)const{
        U pivot[128]{},pre[128]{};vector<U> out;
        for(U orig:sol){
            U x=orig,y=orig;
            for(int j=0;j<r;j++){
                U w=app(A,u64(orig>>(D*j))&b.mask);
                EACH(a,P[j])x^=w<<(D*lo(a));
            }
            while(x&&pivot[lo(x)]){int i=lo(x);x^=pivot[i];y^=pre[i];}
            if(!x)out.push_back(y);
            else{pivot[lo(x)]=x;pre[lo(x)]=y;}
        }
        return out;
    }
    SpanK<U> space(int op)const{
        SpanK<U> eq;
        for(int i=0;i<D;i++)for(int j=0;j<2;j++){
            U v=b3(i+D*j);
            EACH(a,opcol(op,j))v^=U(A[i])<<(D*lo(a));
            eq.add(v);
        }
        for(int j=0;j<r;j++)for(int i=0;i<d;i++){
            U v=0;
            for(int l=0;l<2;l++){
                u32 u=part(p.b[j],l);
                v|=U(b.xy(b1(i),u&255)^(u&256?b2(i):0))<<(D*l);
            }
            eq.add(v);
        }
        return eq;
    }
};

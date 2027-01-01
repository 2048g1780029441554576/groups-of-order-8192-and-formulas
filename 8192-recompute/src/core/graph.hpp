#pragma once
#include "k3_kern.hpp"
// Eigene Zählung großer Schichten als invariante Graphen im Erweiterungsmodul.
// Ein und dieselbe Scherung wirkt auf alle Blöcke.
struct Block {int pol,k,j;};
struct Modul {u64 aut;vector<Block> blocks;};
vector<Modul> typ[8];
void read_modules(){
    ifstream in("work/module");
    int h,n;u64 a;
    while(in>>h>>a>>n){
        Modul m{a,{}};
        for(int i=0;i<n;i++){
            int pol,l;in>>pol>>l;
            for(int j=0;j<l;j++){int k;in>>k;assert(in);m.blocks.push_back({pol,k,j});}
        }
        typ[h].push_back(move(m));
    }
    assert(in.eof());
    for(int h0=1;h0<=7;h0++){
        u64 mass=0,o=gl(h0);
        for(auto& m:typ[h0]){assert(o%m.aut==0);mass+=o/m.aut;}
        assert(mass==o);
    }
}
void read_more(){
    for(int e:{6,7}){
        ifstream f("work/eltern4"+to_string(e));
        int id,n;u64 mass=0;
        while(f>>id>>n){
            Parent p;p.d=4;p.id=id;p.order=4+e;
            p.q.resize(e);for(auto& x:p.q)f>>x;
            p.t=pc_kernel(p).size();assert(p.t<=24 && n>0 && gl(4)%n==0);mass+=gl(4)/n;
            Key key{p.order,id};ord[key]=n;
            auto& v=table[key];
            for(int j=0;j<n;j++){
                vector<int> g(4);for(auto& x:g)f>>x;
                assert(f);v.emplace_back(1,g);
            }
            if(p.t>=2)lists[{4,e}].push_back(move(p));
        }
        assert(f.eof()&&mass==gaussian(10,e));
    }
}
namespace Graph {
using Vec=array<u32,32>;
Vec poly(const u32* T,int t,u32 p){
    Vec r{};
    for(int i=0;i<t;i++){
        for(int j=high(p);j>=0;j--)r[i]=app(T,r[i])^((p>>j&1)?b1(i):0);
    }
    return r;
}
vector<u32> kern(const Vec& m,int n){
    u32 a[32]={};SpanK<u32> s;
    for(int i=0;i<n;i++)EACH(j,m[i])a[lo(j)]|=b1(i);
    for(int i=0;i<n;i++)s.add(a[i]);
    return s.kernel(n);
}
struct Test{
    int n,m,f,b; // ker P^k, ker P^(k-1), Nullität im Untermodul, Grad
    vector<Vec> obs;
    Test(const Action& a,int p,int k):b(high(p)){
        int t=a.t,r=a.f;
        u32 pol=1,prev=0;
        for(int i=0;i<k;i++){prev=pol;pol=0;EACH(x,u32(p))pol^=prev<<lo(x);}
        auto xs=kern(poly(a.T,t,prev),t);m=xs.size();
        SpanK<u32> s;for(u32 x:xs)assert(s.add(x));
        for(u32 x:kern(poly(a.T,t,pol),t))if(s.add(x))xs.push_back(x);
        n=xs.size();
        if(m==n)return;
        SpanK<u32> y;
        for(u32 z:poly(a.A,r,pol))y.add(z);
        f=r-y.r;
        for(int l=0;l<=a.d*a.e;l++){
            Vec u{},c{};
            for(int j=0;j<t;j++){
                if(l==a.d*a.e)c[j]=a.C[j];
                else EACH(x,a.T[j])c[j]^=a.p.lift[lo(x)][l];
            }
            for(int j=0;j<n;j++){
                u32 v=0,w=0;
                for(int i=high(pol);i>=0;i--){
                    w=app(a.A,w)^app(c.data(),v);
                    v=app(a.T,v)^((pol>>i&1)?xs[j]:0);
                }
                assert(!v);u[j]=y.rem(w);
            }
            obs.push_back(u);
        }
    }
};
}
inline U Action::sockel(){
    using namespace Graph;
    map<Key,Test> checks;U total=0;
    for(const auto& M:typ[h]){
        vector<const Test*> tests;
        bool ok=true;
        for(auto [pol,k,j]:M.blocks){
            auto& q=checks.try_emplace({pol,k},*this,pol,k).first->second;
            if(q.n-q.m<=j*q.b){ok=false;break;}
            tests.push_back(&q);
        }
        if(!ok)continue;
        // Echelonisierung der gleichzeitig auftretenden Hindernisse.
        vector<int> inds;
        for(int i=0;i<(int)tests.size();i++)if(!i||tests[i]!=tests[i-1])inds.push_back(i);
        vector<vector<u32>> basis;vector<int> piv;
        vector<u32> x;
        for(int l=0;l<=d*e;l++){
            x.clear();
            for(int i:inds){auto& a=*tests[i];x.insert(x.end(),a.obs[l].begin(),a.obs[l].begin()+a.n);}
            if(l==d*e)break;
            for(int j=0;j<(int)piv.size();j++)if(x[piv[j]/32]&b1(piv[j]%32))
                for(int k=0;k<(int)x.size();k++)x[k]^=basis[j][k];
            for(int k=0;k<(int)x.size();k++)if(x[k]){
                piv.push_back(32*k+lo(x[k]));basis.push_back(x);break;
            }
        }
        U sum=0;int len=piv.size();assert(len<=28);
        for(u32 w=0;w<b1(len);w++){
            if(w){auto& v=basis[lo(w)];for(int k=0;k<(int)x.size();k++)x[k]^=v[k];}
            int off=0,rank=0,freebits=0;U count=1;
            for(int i=0;i<(int)tests.size();i++){
                auto& a=*tests[i];
                if(!i||tests[i]!=tests[i-1]){
                    SpanK<u32> s;
                    for(int j=0;j<a.m;j++)s.add(x[off+j]);
                    int u=a.m-s.r;
                    for(int j=a.m;j<a.n;j++)s.add(x[off+j]);
                    rank=a.n-s.r-u;freebits=u+a.f;off+=a.n;
                    assert(rank>=0&&rank%a.b==0);
                }
                int skip=a.b*M.blocks[i].j;
                if(rank<=skip){count=0;break;}
                U y=(b3(rank)-b3(skip))*b3(freebits);
                assert(!__builtin_mul_overflow(count,y,&count));
            }
            inc(sum,count);
        }
        U den=U(M.aut)<<len;
        assert(sum%den==0);inc(total,sum/den);
    }
    return total;
}

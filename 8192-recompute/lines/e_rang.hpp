#pragma once
#include "e_base.hpp"
namespace Alt {
using sw=signed _BitInt(256);
template<typename T,int size>struct Upper{
    T m[size]{};
    int rank=0;
    bool add(T x){
        while(x){
            int k=topbit(x);assert(k<size);
            if(!m[k]){m[k]=x;rank++;return true;}
            x^=m[k];
        }
        return false;
    }
    T reduce(T x)const{
        T a=0;
        while(x){
            int j=topbit(x);
            if(m[j])x^=m[j];
            else {T k=T(1)<<j;a|=k;x^=k;}
        }
        return a;
    }
    vector<T> kernel(int n)const{
        vector<T> a;
        for(int i=0;i<n;i++)if(!m[i]){
            T x=T(1)<<i;
            for(int j=i+1;j<n;j++)if(parity(x&m[j]))x|=T(1)<<j;
            a.push_back(x);
        }
        return a;
    }
};
using coeff=__uint128_t;
using Small=Upper<coeff,96>;
using Big=Upper<z,144>;
// q ranges over an n-dimensional space of r by width matrices.
// constraint vectors use coefficient coordinates (one bit per basis matrix).
struct Family{
    int n,r,width;
    w mask;
    const vector<z>& mats;
    vector<vector<coeff>> forbid;
    Family(int r0,int w0,const vector<z>& v):n(v.size()),r(r0),width(w0),mask((w(1)<<width)-1),mats(v){
        assert(r<=6&&n<=88&&width<=55&&r*width<=144);
    }
    bool full(z q)const{
        Upper<w,55> g;
        for(int i=0;i<r;i++,q>>=width)if(!g.add(w(q)&mask))return false;
        return true;
    }
    bool potential()const{
        if(!n)return false;
        coeff rows[6][55]={};
        for(int j=0;j<n;j++)for(int i=0;i<r;i++)
            for(w x=(mats[j]>>(width*i))&mask;x;x&=x-1)rows[i][bit0(x)]|=coeff(1)<<j;
        Upper<u,6> b;
        for(int k=0;k<width;k++){
            u v[96]={};
            for(int i=0;i<r;i++)for(coeff x=rows[i][k];x;x&=x-1)v[bit0(x)]|=1u<<i;
            for(int j=0;j<n;j++)if(b.add(v[j])&&b.rank==r)return true;
        }
        return false;
    }
    void setup(){
        if(!forbid.empty())return;
        forbid.resize(1<<r);
        for(int p=1;p<(1<<r);p++){
            coeff eq[55]={};
            for(int j=0;j<n;j++){
                w y=0;
                for(int l=p;l;l&=l-1)y^=w(mats[j]>>(width*bit0(l)))&mask;
                for(;y;y&=y-1)eq[bit0(y)]|=coeff(1)<<j;
            }
            Small g;
            for(int k=0;k<width;k++)if(g.add(eq[k]))forbid[p].push_back(eq[k]);
        }
    }
    // Reduced bases with increasing highest pivot. Subtract the zero map
    // up front. Stop as soon as the kernel of all conditions is trivial.
    sw mob(const Small& q,int a=0,int prev=0,int piv=0)const{
        if(q.rank==n)return 0;
        sw ans=(sw(1)<<(n-q.rank))-1;
        for(int j=prev;j<r;j++){
            int b=(1<<j),f=(b-1)^piv;
            for(int k=f;;k=(k-1)&f){
                Small x=q;
                for(coeff row:forbid[k+b])x.add(row);
                ans-=(sw(1)<<a)*mob(x,a+1,j+1,piv+b);
                if(!k)break;
            }
        }
        return ans;
    }
    z count(const Small& q={})const{
        sw v=mob(q);assert(v>=0);return z(v);
    }
    bool nonempty(){
        if(!potential())return false;
        for(auto v:mats)if(full(v))return true;
        if(n<10){
            for(int i=1;i<(1<<n);i++)if(full(applyCols(mats.data(),i)))return true;
            return false;
        }
        setup();return count()>0;
    }
};
struct Quotient{
    Big b;
    z val[144]={};
    int f=0;
    void finish(int m){
        assert(m<=144);
        for(int j=0;j<m;j++){
            if(!b.m[j])val[j]=z(1)<<f++;
            else val[j]=applyCols(val,b.m[j]^(z(1)<<j));
        }
        assert(f==m-b.rank);
    }
    z operator()(z x)const{return applyCols(val,x);}
};
struct Pencil {
    // M(q) times free parameters, plus shift. All projected to the quotient.
    Family &F;
    int n,u0,f;
    z ts[25][96];
    Pencil(Family& F0,int l,int ff):F(F0),n(F.n),u0(l),f(ff){
        assert(l<=24 && f+n<226 && n<=88);
    }
    z direct()const{
        z q=0,y[25]={},ans=0;
        for(u v=1;v<(1u<<n);v++){
            int j=bit0(v);q^=F.mats[j];
            for(int i=0;i<=u0;i++)y[i]^=ts[i][j];
            if(!F.full(q))continue;
            Big b;for(int i=0;i<u0;i++)b.add(y[i]);
            if(!b.add(y[u0]))ans+=z(1)<<(f-b.rank);
        }
        return ans;
    }
    z param()const{
        z ans=0,x[96];copy_n(ts[u0],n,x);
        for(int k=0;k<(1<<u0);k++){
            if(k)for(int j=0;j<n;j++)x[j]^=ts[bit0(k)][j];
            coeff eq[144]={};
            for(int i=0;i<n;i++)for(z v=x[i];v;v&=v-1)eq[bit0(v)]^=coeff(1)<<i;
            Small q;
            for(int j=0;j<f;j++)q.add(eq[j]);
            ans+=F.count(q);
        }
        if(f>=u0)return product(ans,z(1)<<(f-u0));
        return exact(ans,z(1)<<(u0-f));
    }
    z fourier()const{
        // Only the occupied dual directions have to be visited.
        coeff row[24][25]={};
        assert(f<=24);
        for(int i=0;i<=u0;i++)for(int j=0;j<n;j++)
            for(z y=ts[i][j];y;y&=y-1)row[bit0(y)][i]^=coeff(1)<<j;
        sw ans=0;
        coeff curr[25]={};
        for(u y=0;y<(1u<<f);y++){
            if(y)for(int i=0;i<=u0;i++)curr[i]^=row[bit0(y)][i];
            Small q;
            for(int i=0;i<u0;i++)q.add(curr[i]);
            sw v=F.count(q);
            if(v&&q.add(curr[u0]))v=2*sw(F.count(q))-v;
            ans+=v;
        }
        assert(ans>=0);return z(ans);
    }
    z sum(bool test=false){
        if(!n)return 0;
        if(n<=min(f,u0)+F.r+1&&n<=17){
            z v=direct();
            if(test && min(f,u0)<=6){
                F.setup();assert(v==(u0<f?param():fourier()));
            }
            return v;
        }
        F.setup();
        z v=f<=u0?fourier():param();
        if(test&&n<=12)assert(v==direct());
        return v;
    }
};
}

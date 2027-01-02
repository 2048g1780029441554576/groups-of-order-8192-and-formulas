#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <tuple>
#include <vector>
#include <unordered_map>
#include <omp.h>
using namespace std;
using u=unsigned;
using w=uint64_t;
using z=__uint128_t;
inline int bit0(z x){return w(x)?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
inline int topbit(z x){return (x>>64)?127-__builtin_clzll(x>>64):63-__builtin_clzll(x);}
inline int parity(z x){return __builtin_parityll(x^(x>>64));}
inline string str(z x){return x<10?string(1,'0'+x):str(x/10)+char('0'+x%10);}
inline z product(z a,z b){z p;if(__builtin_mul_overflow(a,b,&p))abort();return p;}
inline void plusEq(z &a,z b){if(__builtin_add_overflow(a,b,&a))abort();}
inline z exact(z a,z b){assert(b&&a%b==0);return a/b;}
inline z frame(int n,int r){if(n<r)return 0;z a=1;for(int i=0;i<r;i++)a=product(a,(z(1)<<n)-(z(1)<<i));return a;}
inline z gl(int n){return frame(n,n);}
inline z gr(int n,int r){return exact(frame(n,r),gl(r));}
template<class T,class I> T applyCols(const T *v,I mask){
    T a=0;
    for(;mask;mask&=mask-1)a^=v[bit0(mask)];
    return a;
}
template<class T,int N>struct Gauss{
    T b[N]={};
    int rank=0;
    bool add(T x){
        while(x){
            int i=bit0(x);assert(i<N);
            if(!b[i]){b[i]=x;rank++;return true;}
            x^=b[i];
        }
        return false;
    }
    T rem(T x)const{
        T y=0;
        while(x){
            int i=bit0(x);
            if(b[i])x^=b[i];
            else {y^=T(1)<<i;x&=x-1;}
        }
        return y;
    }
    T solve(T x,int n)const{
        for(int i=n-1;i>=0;i--)if(b[i]&&parity(x&b[i]))x^=T(1)<<i;
        return x;
    }
    vector<T> kernel(int n)const{
        vector<T> f; f.reserve(n-rank);
        for(int i=0;i<n;i++)if(!b[i])f.push_back(solve(T(1)<<i,n));
        return f;
    }
};
template<class T> void rref(int n,int k,auto f){
    if(n<k)return;
    T out[16];
    auto rec=[&](auto&& self,int m,int l,T free)->void{
        if(!l){f(out);return;}
        if(m>l)self(self,m-1,l,free|(T(1)<<(m-1)));
        for(T a=free;;a=(a-1)&free){
            out[k-l]=(T(1)<<(m-1))|a;
            self(self,m-1,l-1,free);
            if(!a)break;
        }
    };
    rec(rec,n,k,0);
}
// Matrices: n consecutive columns of n bits, acting on column vectors.
inline w eye(int n){w x=0;for(int i=0;i<n;i++)x|=w(1)<<(i*(n+1));return x;}
inline u col(w a,int n,int i){return (a>>(n*i))&((1u<<n)-1);}
inline u act(w a,int n,u x){
    u y=0;for(;x;x&=x-1)y^=col(a,n,bit0(x));return y;
}
inline w times(w a,w b,int n){
    w c=0;for(int i=0;i<n;i++)c|=w(act(a,n,col(b,n,i)))<<(n*i);
    return c;
}
inline w transpose(w a,int n){
    w b=0;
    for(int i=0;i<n;i++)for(u x=col(a,n,i);x;x&=x-1)b|=w(1)<<(bit0(x)*n+i);
    return b;
}
inline w inv(w a,int n){
    u m[8]={};
    for(int i=0;i<n;i++){
        u x=col(a,n,i)|(1u<<(n+i));
        while((x&((1u<<n)-1))&&m[bit0(x)])x^=m[bit0(x)];
        if(!(x&((1u<<n)-1)))return 0;
        m[bit0(x)]=x;
    }
    w b=0;
    for(int i=n-1;i>=0;i--){
        u y=m[i]^(1u<<i);
        while(y&((1u<<n)-1))y^=m[bit0(y)];
        m[i]=y^(1u<<i);b|=w(y>>n)<<(n*i);
    }
    return b;
}
inline u mix2(u a,u x,int r){
    u l=x&((1u<<r)-1),h=x>>r;
    return (l*(a&1))^(h*((a>>2)&1))^((l*((a>>1)&1))<<r)^((h*((a>>3)&1))<<r);
}
inline u both(w p,u x,int r){
    return act(p,r,x&((1<<r)-1))|(act(p,r,x>>r)<<r);
}
constexpr u two[6]={9,13,6,14,7,11};
struct Auto{
    w p;u c;
    u apply(u x,int r)const{return both(p,mix2(c,x,r),r);}
    w key(int)const{return (p<<4)|c;}
};
struct Pair{
    int r,b;
    u S=0,v[9]={};
    Gauss<u,12> span;
    vector<u> perp;
    void finish(){
        span={};
        for(int i=0;i<b;i++)assert(span.add(v[i]));
        perp=span.kernel(2*r);
    }
    int rows(bool incl)const{
        Gauss<u,6> g;
        auto add=[&](u x){g.add(x&((1<<r)-1));g.add(x>>r);};
        for(int i=0;i<b;i++)add(v[i]);
        if(incl)add(S);
        return g.rank;
    }
    bool full()const{
        if(rows(true)!=r)return false;
        int ok=0;
        auto add=[&](u x){
            u l=x&((1<<r)-1),h=x>>r;
            ok|=(l!=0)+2*(h!=0)+4*(l!=h);
        };
        add(S);for(int i=0;i<b;i++)add(v[i]);
        return ok==7;
    }
    // Equations on P: (R y)P^t in target Y for all y, and R S P^t = target S.
    Gauss<w,40> eq(const Pair& other,u R)const{
        Gauss<w,40> g;
        for(int i=0;i<b;i++){
            u x=mix2(R,v[i],r);
            for(u a:other.perp){
                w y=0;
                for(u t=x;t;t&=t-1){
                    int j=bit0(t);
                    y^=w((a>>((j>=r)?r:0))&((1<<r)-1))<<(r*(j%r));
                }
                g.add(y);
            }
        }
        u x=mix2(R,S,r);
        for(int j=0;j<2*r;j++){
            w y=w((other.S>>j)&1)<<(r*r);
            for(u t=(x>>((j/r)*r))&((1u<<r)-1);t;t&=t-1)y^=w(1)<<(r*bit0(t)+(j%r));
            g.add(y);
        }
        return g;
    }
    // Search column by column. Free variables are assigned from high to low.
    bool visit(const Gauss<w,40>& g,auto fn)const{
        if(g.b[r*r])return false;
        w eq2[36]={};
        w one=w(1)<<(r*r);
        for(int i=0;i<r*r;i++)if(g.b[i]){
            w y=g.b[i];
            while(y&(one-1)){
                int j=topbit(y&(one-1));
                if(!eq2[j]){eq2[j]=y;break;}
                y^=eq2[j];
            }
            if(y==one)return false;
        }
        auto rec=[&](auto &&self,int j,w x,Gauss<u,6> f)->bool{
            if(j==r*r)return fn(x^one);
            if(eq2[j]){
                if(parity(eq2[j]&x))x|=w(1)<<j;
                if((j+1)%r==0&&!f.add((x>>(j+1-r))&((1<<r)-1)))return false;
                return self(self,j+1,x,f);
            }
            for(int k=0;k<2;k++){
                w y=x|(w(k)<<j);
                auto h=f;
                if((j+1)%r==0&&!h.add((y>>(j+1-r))&((1<<r)-1)))continue;
                if(self(self,j+1,y,h))return true;
            }
            return false;
        };
        return rec(rec,0,one,{});
    }
    bool equiv(const Pair& other)const{
        for(u R:two)if(visit(eq(other,R),[](w){return true;}))return true;
        return false;
    }
    vector<Auto> elements()const{
        vector<Auto> H;
        for(u R:two)visit(eq(*this,R),[&](w p){H.push_back({p,R});return false;});
        assert(!H.empty());return H;
    }
    pair<w,vector<Auto>> generators()const{
        w order=0;
        vector<Auto> H;
        for(u R:two)if(visit(eq(*this,R),[&](w p){H.push_back({p,R});return true;}))++order;
        auto g=eq(*this,9);
        for(int i=0;i<r;i++){
            int n=0;
            auto choose=[&](Gauss<w,40>& a,u y){
                for(int j=0;j<r;j++)a.add((w(1)<<(i*r+j))|(w((y>>j)&1)<<(r*r)));
            };
            for(u y=1;y<(1u<<r);y++){
                auto f=g;choose(f,y);
                if(visit(f,[&](w p){if(y!=(1u<<i))H.push_back({p,9});return true;}))n++;
            }
            assert(n);order*=n;choose(g,1u<<i);
        }
        return {order,H};
    }
    w induced(Auto h)const{
        u table[4096]={};
        for(int i=0;i<b;i++)for(int j=0;j<(1<<i);j++)
            table[applyCols(v,j)^v[i]]=j|(1<<i);
        w a=0;for(int i=0;i<b;i++){
            u k=table[h.apply(v[i],r)];assert(k);
            a|=w(k)<<(i*b);
        }
        assert(h.apply(S,r)==S);return a;
    }
};
inline ostream& operator<<(ostream& o,const Pair& p){
    o<<p.r<<" "<<p.b<<" "<<p.S;for(int i=0;i<p.b;i++)o<<" "<<p.v[i];return o;
}
inline istream& operator>>(istream& in,Pair& p){
    if(in>>p.r>>p.b>>p.S){
        for(int i=0;i<p.b;i++)in>>p.v[i];
        assert(in);p.finish();
    }
    return in;
}

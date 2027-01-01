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
#include <chrono>
// Ein Prozess je unabhängiges Profil, keine innere Parallelität.
double omp_get_wtime(){return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();}
using namespace std;
using u=unsigned;
using w=uint64_t;
using z=unsigned _BitInt(256);
inline int bit0(z x){assert(x);return __builtin_ctzg(x);}
inline int topbit(z x){assert(x);return 255-__builtin_clzg(x);}
inline int parity(z x){x^=x>>128;return __builtin_parityll(x^(x>>64));}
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
inline z eye(int n){z x=0;for(int i=0;i<n;i++)x|=z(1)<<(i*(n+1));return x;}
inline u col(z a,int n,int i){return (a>>(n*i))&((1u<<n)-1);}
inline u act(z a,int n,u x){
    u y=0;for(;x;x&=x-1)y^=col(a,n,bit0(x));return y;
}
inline z times(z a,z b,int n){
    z c=0;for(int i=0;i<n;i++)c|=z(act(a,n,col(b,n,i)))<<(n*i);
    return c;
}
inline z transpose(z a,int n){
    z b=0;
    for(int i=0;i<n;i++)for(u x=col(a,n,i);x;x&=x-1)b|=z(1)<<(bit0(x)*n+i);
    return b;
}
inline z inv(z a,int n){
    u m[10]={};
    for(int i=0;i<n;i++){
        u x=col(a,n,i)|(1u<<(n+i));
        while((x&((1u<<n)-1))&&m[bit0(x)])x^=m[bit0(x)];
        if(!(x&((1u<<n)-1)))return 0;
        m[bit0(x)]=x;
    }
    z b=0;
    for(int i=n-1;i>=0;i--){
        u y=m[i]^(1u<<i);
        while(y&((1u<<n)-1))y^=m[bit0(y)];
        m[i]=y^(1u<<i);b|=z(y>>n)<<(n*i);
    }
    return b;
}
// Adapted from block.hpp for general linear groups up to degree ten.
z parse128(const string& s){
    assert(!s.empty());z v=0;
    for(char c:s){
        assert(c>='0'&&c<='9');
        v=product(v,10);plusEq(v,c-'0');
    }
    return v;
}
struct Cls{z mat,size;vector<z> commute;};
vector<Cls> glclasses[11];
void readgl(){
    ifstream f("e_gl");
    int n,k;string a,s;
    while(f>>n>>s>>a>>k){
        assert(n>=0 && n<=10 && k>=0);
        Cls c{parse128(a),parse128(s),{}};
        for(int i=0;i<k;i++){
            string v;f>>v;z m=parse128(v);
            assert(inv(m,n)&&times(m,c.mat,n)==times(c.mat,m,n));c.commute.push_back(m);
        }
        assert(n==0||inv(c.mat,n));
        glclasses[n].push_back(move(c));
    }
    assert(f.eof());
    for(int i=0;i<=10;i++){z tot=0;for(auto&c:glclasses[i])plusEq(tot,c.size);assert(tot==gl(i));}
}
struct Representative{z mat,weight;};
z blockOrder(int n,int b){return product(gl(n-b),z(1)<<(b*(n-b)));}
vector<Representative> lower(int n,int b,z a){
    assert(n>=b&&n<=10&&(!b||inv(a,b)));
    if(n==b)return {{a,1}};
    int l=n-b;
    vector<Representative> out;
    z tot=0;
    for(auto& c:glclasses[l]){
        assert(l*b<=20); Gauss<u,20> G;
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
            for(u i=0;i<o.size();i++)for(z m:c.commute){
                u y=0;
                for(int j=0;j<b;j++)y|=act(m,l,col(o[i],l,j))<<(l*j);
                y=G.rem(y);
                if(!seen[y]){o.push_back(y);seen[y]=true;}
            }
            z g=0;
            for(int j=0;j<b;j++)g|=z(col(a,b,j)|(col(x,l,j)<<b))<<(n*j);
            for(int j=0;j<l;j++)g|=z(col(c.mat,l,j))<<(n*(b+j)+b);
            z size=product(product(c.size,o.size()),1u<<G.rank);
            plusEq(tot,size);out.push_back({g,size});
        }
    }
    assert(tot==blockOrder(n,b));
    return out;
}
struct Extra{z K;u pi;z size;};
vector<Extra> extra[8];
void prepare(){
    readgl();
    for(int k=0;k<=7;k++){
        z tot=0;
        for(auto& c:glclasses[k]){
            Gauss<u,8> m;
            z kt=transpose(c.mat,k);
            for(int i=0;i<k;i++)m.add(col(kt,k,i)^(1u<<i));
            bool seen[128]={};
            for(u x=0;x<(1u<<k);x++)if(!seen[x]&&m.rem(x)==x){
                vector<u> orbit={x};seen[x]=true;
                for(u i=0;i<orbit.size();i++)for(z a:c.commute){
                    u y=m.rem(act(transpose(a,k),k,orbit[i]));
                    if(!seen[y]){orbit.push_back(y);seen[y]=true;}
                }
                z size=product(c.size,orbit.size()<<m.rank);
                extra[k].push_back({c.mat,x,size});plusEq(tot,size);
            }
        }
        assert(tot==(gl(k)<<k));
    }
}

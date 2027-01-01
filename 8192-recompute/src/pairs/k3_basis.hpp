#pragma once
#ifdef NDEBUG
#error "Assertions erforderlich"
#endif
#include <bits/stdc++.h>
#include <immintrin.h>
#include <omp.h>
#include <sys/resource.h>
using namespace std;
using u32=uint32_t;
using u64=uint64_t;
using U=__uint128_t;
inline int lo(u32 x){return __builtin_ctz(x);}
inline int lo(u64 x){return __builtin_ctzll(x);}
inline int lo(U x){return u64(x)?lo(u64(x)):64+lo(u64(x>>64));}
inline int pop(u32 a){return __builtin_popcount(a);}
inline u32 b1(int j){return u32(1)<<j;}
inline u64 b2(int j){return u64(1)<<j;}
inline U b3(int j){assert(j>=0&&j<128);return U(1)<<j;}
#define EACH(s,v) for(auto s=(v);s;s&=s-1)
inline string decimal(U a){string s;do{s+=char('0'+a%10);a/=10;}while(a);reverse(s.begin(),s.end());return s;}
inline U parse(const string& s){U z=0;assert(s.size());for(char c:s){
    assert(isdigit(c)&&!__builtin_mul_overflow(z,U(10),&z)&&!__builtin_add_overflow(z,U(c-'0'),&z));
}return z;}
inline void inc(U& a,U x,U weight=1){U z;assert(!__builtin_mul_overflow(x,weight,&z)&&!__builtin_add_overflow(a,z,&a));}
template<class T,class I> inline T app(const T* a,I x){T y=0;EACH(v,x)y^=a[lo(v)];return y;}
template<class T> struct SpanK{
    T p[8*sizeof(T)]{};int r=0;
    bool add(T x){
        while(x){int i=lo(x);if(!p[i]){p[i]=x;r++;return true;}x^=p[i];}return false;
    }
    T rem(T x)const{
        T y=0;while(x){int i=lo(x);if(p[i])x^=p[i];else{T b=x&-x;y|=b;x^=b;}}return y;
    }
    vector<T> kernel(int n)const{
        vector<T> out;
        for(int i=0;i<n;i++)if(!p[i]){
            T v=T(1)<<i;
            for(int j=i-1;j>=0;j--){
                auto x=v&p[j];u64 a=x;
                if constexpr(sizeof(T)>8)a^=u64(x>>64);
                if(__builtin_parityll(a))v|=T(1)<<j;
            }
            out.push_back(v);
        }
        assert(int(out.size())+r==n);return out;
    }
};
template<class T> struct BasisK{
    T p[8*sizeof(T)]{};u32 a[8*sizeof(T)]{};
    void add(T x,u32 v){
        while(x){int i=lo(x);if(!p[i]){p[i]=x;a[i]=v;return;}x^=p[i];v^=a[i];}
        abort();
    }
    u32 coords(T x)const{u32 v=0;while(x){int i=lo(x);assert(p[i]);v^=a[i];x^=p[i];}return v;}
};
inline u64 gl(int n){u64 z=1;for(int i=0;i<n;i++)assert(!__builtin_mul_overflow(z,b2(n)-b2(i),&z));return z;}
inline double cpu(){timespec t{};assert(!clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t));return t.tv_sec+1.e-9*t.tv_nsec;}
inline long mem(){rusage ru{};getrusage(RUSAGE_SELF,&ru);return ru.ru_maxrss;}
template<class F> void spaces(int n,int h,F fun){
    assert(n<31&&h<=8&&h<=n);
    u32 z[8]={};
    if(!h){fun(z);return;}
    u32 p=b1(h)-1;
    while(p<b1(n)){
        u32 piv[8],mask[8];int off[8],i=0,k=0;
        EACH(a,p){
            piv[i]=a&-a;mask[i]=(b1(n)-2*piv[i])&~p;
            off[i]=k;k+=pop(mask[i]);i++;
        }
        assert(k<63);
        for(u64 j=0;j<b2(k);j++){
            for(i=0;i<h;i++)z[i]=piv[i]|_pdep_u32(j>>off[i],mask[i]);
            fun(z);
        }
        u32 u=p&-p,v=p+u;p=v|(((p^v)>>2)>>lo(u));
    }
}
using MatrixK=array<u32,8>;
inline MatrixK unitK(int n){MatrixK a{};for(int i=0;i<n;i++)a[i]=b1(i);return a;}
inline MatrixK inverseK(MatrixK a,int n){
    BasisK<u32> b;
    for(int j=0;j<n;j++)b.add(a[j],b1(j));
    MatrixK v{};for(int i=0;i<n;i++)v[i]=b.coords(b1(i));return v;
}
inline MatrixK prodK(const MatrixK& a,const MatrixK& b,int n){
    MatrixK v{};for(int j=0;j<n;j++)v[j]=app(a.data(),b[j]);return v;
}
using ClassK=pair<u64,MatrixK>;
inline vector<ClassK> glclasses(int n){
    assert(n<=4);
    vector<ClassK> out;set<MatrixK> seen;u64 total=0;
    for(u32 j=0;j<b1(n*n);j++){
        MatrixK a{};SpanK<u32> c;
        for(int l=0;l<n;l++)c.add(a[l]=(j>>(l*n))&(b1(n)-1));
        if(c.r!=n||!seen.insert(a).second)continue;
        vector<MatrixK> q{a};
        for(size_t t=0;t<q.size();t++)for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){
            MatrixK v=q[t];v[x]^=v[y];for(int i=0;i<n;i++)if(v[i]&b1(x))v[i]^=b1(y);
            if(seen.insert(v).second)q.push_back(v);
        }
        out.push_back({q.size(),a});total+=q.size();
    }
    assert(total==gl(n));return out;
}

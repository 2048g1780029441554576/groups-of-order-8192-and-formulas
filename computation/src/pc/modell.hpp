// Aus basis2048/klasse4/modell.hpp. Die obere Kopplung wird als Kernbasis
// ausgegeben, ihre k-Unterräume als zweite Grassmann-Mannigfaltigkeit behandelt.
#pragma once
#define PART_OF_CENSUS
#include "../free/quadrics.hpp"
#include "../parents/aut_list.hpp"
#include <tuple>
#include <numeric>
#include <fstream>
#include <chrono>
#include <cstring>
#include <iomanip>
#include <bit>
using v32=unsigned;
using v64=uint64_t;
inline int loBit(v64 x){return __builtin_ctzll(x);}
inline int loBit(U x){return v64(x)?__builtin_ctzll(v64(x)):64+__builtin_ctzll(v64(x>>64));}
inline int loBit(v32 x){return __builtin_ctz(x);}
inline int par(v64 x){return __builtin_parityll(x);}
inline v64 one(int i){return v64(1)<<i;}
inline v32 unit(int i){return v32(1)<<i;}
#define BITS(k,v) for(auto k=(v);k;k&=k-1)
template<class T> inline T app(const T* m,v64 val){T out=0;BITS(a,val)out^=m[loBit(a)];return out;}
template<class T> struct Piv {
    T b[8*sizeof(T)]={},repr[8*sizeof(T)]={};
    int rank=0;
    T add(T x,T u=0){
        while(x){
            int i=loBit(x);
            if(!b[i]){b[i]=x;repr[i]=u;rank++;return 0;}
            x^=b[i];u^=repr[i];
        }
        return u;
    }
    T project(T& x)const{
        T out=0;
        BITS(a,x){int i=loBit(a); x^=b[i];out^=repr[i];a^=(b[i]&~(T(1)<<i));}
        return out;
    }
    T coords(T x)const{T a=project(x);assert(!x);return a;}
    T rem(T x)const{project(x);return x;}
};
struct Matrix{
    v32 col[8]={};
    v32 operator()(v32 v) const {return app(col,v);}
    v32 pull(v32 row,int dim)const{v32 a=0;for(int i=0;i<dim;i++)a|=par(row&col[i])<<i;return a;}
    Matrix inverse(int n)const{
        Matrix a;Piv<v32> p;
        for(int i=0;i<n;i++)p.add(col[i],unit(i));
        assert(p.rank==n);for(int i=0;i<n;i++)a.col[i]=p.coords(unit(i));return a;
    }
};
struct Input{int order,id,d;vector<int> q;};
struct Auto{
    Matrix G,H;
    v32 sym[28]={},sy[16]={};
    v64 weight=1;
    bool identity=true;
};
struct Base{
    int d,e,h,t,D,cols[28],rows[28],m,off,nvar,dp,np;
    v32 q[28]={},E[6]={},syz[16]={},mask;
    Piv<v32> quadratic,linear;
    void init(const Input& in,int last){
        d=in.d;e=in.q.size();h=last;
        auto y=syzygies(d,in.q);t=y.size();assert(t<=15);
        D=d*(d+1)/2;m=d+1;off=D*h;nvar=off+e*m;dp=d*e;np=dp+e*h+h;
        assert(d<=7&&e<=6&&h<=6);
        mask=unit(d)-1;
        for(int a=0;a<d;a++)for(int b=a;b<d;b++){
            int i=mon[a][b];cols[i]=a;rows[i]=b;
        }
        for(int j=0;j<e;j++){
            E[j]=in.q[j];quadratic.add(E[j],unit(j));
            BITS(a,E[j])q[loBit(a)]|=unit(j);
        }
        for(int i=0;i<t;i++){syz[i]=y[i];linear.add(y[i],unit(i));}
        assert(quadratic.rank==e && linear.rank==t);
    }
    Auto make(const vector<int>& g,v64 weight)const{
        Auto a;a.weight=weight;
        for(int j=0;j<d;j++){a.G.col[j]=g[j];a.identity&=unsigned(g[j])==unit(j);}
        if(a.identity){
            for(int j=0;j<D;j++)a.sym[j]=unit(j);
            for(int j=0;j<e;j++)a.H.col[j]=unit(j);
            for(int j=0;j<t;j++)a.sy[j]=unit(j);
            return a;
        }
        v32 dual[8]={};for(int i=0;i<d;i++)dual[i]=a.G.pull(unit(i),d);
        for(int i=0;i<D;i++)
            BITS(x,dual[cols[i]])BITS(y,dual[rows[i]])
                a.sym[i]^=unit(mon[loBit(x)][loBit(y)]);
        for(int i=0;i<e;i++){
            v32 w=quadratic.coords(app(a.sym,E[i]));
            BITS(k,w)a.H.col[loBit(k)]|=unit(i);
        }
        for(int i=0;i<t;i++){
            v32 z=0;
            for(int j=0;j<e;j++){
                v32 v=0;
                BITS(b,a.H.col[j])v^=syz[i]>>(loBit(b)*m);
                z|=(a.G.pull(v&mask,d)|(v&unit(d)))<<(j*m);
            }
            a.sy[i]=linear.coords(z);
        }
        return a;
    }
};
struct Lift{
    const Auto* a;
    Matrix R,inv;
};
struct Pair{
    v32 chi,alt;
};
struct Layer{
    const Base& b;
    v32 Urow[6]={},B[8][6]={},S[6]={},qvs[6]={};
    Piv<v32> sub;
    Layer(const Base& base,const v32* r):b(base){
        for(int i=0;i<b.h;i++){
            v32 x=app(b.syz,r[i]);Urow[i]=r[i];sub.add(r[i],unit(i));
            for(int j=0;j<b.e;j++){
                for(int l=0;l<b.d;l++)if(x>>(j*b.m+l)&1)B[l][j]|=unit(i);
                if(x>>(j*b.m+b.d)&1)S[j]|=unit(i);
            }
        }
        assert(sub.rank==b.h);
    }
    // Return -1 if the transformed row space has smaller canonical basis,
    // +1 if larger, and 0 if preserved. Rows use their least nonzero pivot.
    int image(const Auto& g,Lift& out,bool compare)const{
        out.a=&g;
        if(g.identity){
            for(int j=0;j<b.h;j++)out.R.col[j]=unit(j);
            out.inv=out.R;
            return 0;
        }
        bool stable=true;
        v32 r[6]={};
        for(int i=0;i<b.h;i++){
            r[i]=app(g.sy,Urow[i]);v32 u=r[i],z=sub.project(u);
            if(u)stable=false;
            BITS(a,z)out.R.col[loBit(a)]|=unit(i);
        }
        if(stable){out.inv=out.R.inverse(b.h);return 0;}
        if(!compare)return 1;
        for(int i=0;i<b.h;i++){
            int j=i;
            for(int k=i+1;k<b.h;k++)if(loBit(r[k])<loBit(r[j]))j=k;
            swap(r[j],r[i]);int p=loBit(r[i]);
            for(int l=0;l<b.h;l++)if(l!=i && (r[l]>>p&1))r[l]^=r[i];
        }
        for(int i=0;i<b.h;i++)if(r[i]!=Urow[i])return r[i]<Urow[i]?-1:1;
        abort();
    }
    v32 imagePair(const Lift& g,v32 z)const{
        if(g.a->identity)return z;
        v32 out=0;
        for(int j=0;j<b.h;j++){
            v32 u=0;
            BITS(a,g.R.col[j])u^=z>>(b.m*loBit(a));
            out|=(g.a->G.pull(u&b.mask,b.d)|(u&unit(b.d)))<<(b.m*j);
        }
        return out;
    }
    vector<Pair> possible()const{
        // Variables are (C,T), followed by an alternating form on W.
        int e=b.e,d=b.d,m=b.m,n=b.h*m;
        int idx[7][7]={},off=n;
        for(int i=0;i<e;i++)for(int j=i+1;j<e;j++)idx[i][j]=idx[j][i]=off++;
        assert(off<32);
        Piv<v32> eq;
        for(int j=0;j<e;j++){
            for(int i=0;i<d;i++){
                v32 v=0;
                BITS(a,S[j])v^=unit(loBit(a)*m+i);
                BITS(a,B[i][j])v^=unit(loBit(a)*m+d);
                eq.add(v);if(eq.rank==off)return {};
            }
            for(int l=0;l<b.D;l++){
                int i=b.cols[l],k=b.rows[l];
                v32 v=0;
                BITS(a,B[i][j])v^=unit(loBit(a)*m+k);
                if(i==k){BITS(a,B[i][j])v^=unit(loBit(a)*m+d);}
                else {BITS(a,B[k][j])v^=unit(loBit(a)*m+i);}
                BITS(a,b.q[l]&~unit(j))v^=unit(idx[j][loBit(a)]);
                eq.add(v);if(eq.rank==off)return {};
            }
        }
        vector<Pair> basis;
        for(int i=0;i<off;i++)if(!eq.b[i]){
            v32 x=unit(i);
            for(int j=i-1;j>=0;j--)if(par(eq.b[j]&x))x|=unit(j);
            v32 chi=x&(unit(n)-1);assert(chi);
            basis.push_back({chi,x>>n});
        }
        return basis;
    }
};
using u32=v32;
using u128=U;
using SmallMat=Matrix;
template<class T> using PivT=Piv<T>;
inline int lo64(u64 v){return loBit(v);}

#pragma once
#include "k3_affin.hpp"
// Sieve für injektive Quadriken und affine Fixpunkte. Die Spalten von q
// liegen erst in D, die Liftgleichung wird in D^2/N gerechnet.
struct Quot{
    U image[72]{};int m=0;
    explicit Quot(const SpanK<U>& n,int size){
        for(int i=size-1;i>=0;i--){
            if(n.p[i])image[i]=app(image,n.p[i]^b3(i));
            else image[i]=b3(m++);
        }
    }
    U proj(U x)const{return app(image,x);}
};
struct Sieve{
    struct Rel{int rank;u32 row[6];u32 free;int mob;};
    vector<Rel> all;
    void init(int r){
        for(int l=0;l<=r;l++)spaces(r,l,[&](const u32* row){
            Rel z{};z.free=b1(r)-1;z.rank=l;
            for(int j=0;j<l;j++){z.row[j]=row[j];z.free^=row[j]&-row[j];}
            z.mob=(l%2?-1:1)*int(b1(l*(l-1)/2));all.push_back(z);
        });
    }
};
Sieve sieve[7];
struct Mass{
    const Ring& b;int r,n,m;
    u64 C[64]{},L[12][64]{}; // Spalten im Quotienten, nur m<=64
    vector<U> sol;
    vector<vector<u64>> deps;
    Mass(const Ring& b0,int r0,const vector<U>& z,const SpanK<U>& N,const Poly& f):
        b(b0),r(r0),n(z.size()),m(2*b.D-N.r),sol(z),deps(b1(r)){
        assert(m<=64&&n<64);
        Quot Q(N,2*b.D);
        for(int j=0;j<n;j++){
            if(!f.zero){C[j]=Q.proj(f.lin[j]);for(auto u:f.pair[j])assert(!u);}
            for(int l=0;l<r;l++){
                U x=u64(sol[j]>>(l*b.D))&b.mask;
                L[l*2][j]=Q.proj(x);L[l*2+1][j]=Q.proj(x<<b.D);
            }
        }
        for(u32 a=1;a<b1(r);a++){
            SpanK<u64> H;
            for(int i=0;i<n;i++){
                u64 x=0;EACH(j,a)x^=u64(sol[i]>>(lo(j)*b.D));
                EACH(j,x&b.mask)H.p[lo(j)]|=b2(i);
            }
            SpanK<u64> s;for(int u=0;u<b.D;u++)s.add(H.p[u]);
            for(int i=0;i<n;i++)if(s.p[i])deps[a].push_back(s.p[i]);
        }
    }
    // Der Nullpunkt wird bei jeder Teilsumme abgezogen, da seine
    // Möbius-Gesamtsumme verschwindet.
    U restricted(const vector<u64>& v,u32 cols)const{
        int k=v.size();if(!k)return 0;
        int a=0,idx[12];
        EACH(j,cols){idx[a++]=lo(j)*2;idx[a++]=lo(j)*2+1;}
        u64 M[13][64];
        for(int j=0;j<k;j++){
            for(int i=0;i<a;i++)M[i][j]=app(L[idx[i]],v[j]);
            M[a][j]=app(C,v[j]);
        }
        if(k<=min(a,m)){
            u64 X[13]{};U sum=0;
            for(u32 j=1;j<b1(k);j++){
                SpanK<u64> s;
                for(int l=0;l<a;l++)s.add(X[l]^=M[l][lo(j)]);
                if(!s.add(X[a]^=M[a][lo(j)]))inc(sum,b3(m-s.r));
            }
            return sum;
        }
        if(a<=m){
            u64 x[64];copy_n(M[a],k,x);U sum=0;
            for(u32 j=0;j<b1(a);j++){
                SpanK<u64> w;
                for(int i=0;i<k;i++){if(j)x[i]^=M[lo(j)][i];w.add(x[i]);}
                inc(sum,b3(k-w.r)-1);
            }
            assert(k+m<128);
            return sum<<(m-a);
        }
        u64 T[12][13]={},x[13]{};
        assert(m<12);
        for(int j=0;j<k;j++)for(int l=0;l<=a;l++)EACH(s,M[l][j])T[lo(s)][l]|=b2(j);
        U sum=0;
        for(u32 y=0;y<b1(m);y++){
            SpanK<u64> s;
            for(int i=0;i<=a;i++)if(y)x[i]^=T[lo(y)][i];
            for(int i=0;i<a;i++)s.add(x[i]);
            if(!s.add(x[a]))inc(sum,b3(k-s.r));
        }
        assert(sum>=b3(m));return sum-b3(m);
    }
    U count()const{
        U plus=0,minus=0;
        for(auto& rel:sieve[r].all){
            SpanK<u64> eq;
            for(int i=0;i<rel.rank&&eq.r<n;i++)for(auto x:deps[rel.row[i]])eq.add(x);
            if(eq.r==n)continue;
            inc(rel.mob>0?plus:minus,restricted(eq.kernel(n),rel.free),abs(rel.mob));
        }
        assert(plus>=minus);return plus-minus;
    }
};
// Ergänze I um k weitere Quadriken, die auf beide Zeilen trivial wirken.
struct Extra{
    const SystemK& s;
    const Ring& b;
    int r,D;
    SpanK<U> N;
    Extra(const SystemK& sys,int op):s(sys),b(sys.b),r(s.r),D(s.D),N(s.space(op)){}
    template<class T> U omega(int k,const SpanK<u64>& I,const SpanK<T>& H,T c)const{
        int m=2*D-H.r;
        if(!k)return H.rem(c)?0:b3(m);
        assert(k*D<64);
        u64 v[36];for(int i=0;i<D;i++)v[i]=I.rem(s.A[i]);
        U total=0;
        for(auto& [weight,A]:spare[k]){
            u64 pivot[64]{},pre[64]{},kernel[64];int n=0;
            for(int j=0;j<k;j++)for(int i=0;i<D;i++)if(!I.p[i]){
                u64 y=v[i]<<(D*j),x=b2(D*j+i);
                EACH(l,A[j])y^=b2(D*lo(l)+i);
                while(y&&pivot[lo(y)]){int u=lo(y);y^=pivot[u];x^=pre[u];}
                if(y){pivot[lo(y)]=y;pre[lo(y)]=x;}
                else kernel[n++]=x;
            }
            U sub=0;
            for(u32 a=0;a<b1(2*k);a++){
                auto eq=H;
                for(int j=0;j<n;j++){
                    T z=0;
                    EACH(i,a)z^=T((kernel[j]>>(D*(lo(i)/2)))&b.mask)<<(D*(lo(i)%2));
                    eq.add(z);
                }
                if(!eq.add(c))inc(sub,b3(n+2*D-eq.r));
            }
            inc(total,sub,weight);
        }
        u64 den=gl(k)*b2(2*k);assert(total%den==0);
        return total/den;
    }
    template<class T> U explicitSum(int k,const vector<U>& sol,const Poly& f)const{
        assert(2*D<=int(sizeof(T)*8));
        SpanK<T> base;for(int l=0;l<2*D;l++)if(N.p[l])base.add(T(N.p[l]));
        U ans=0,x=0;
        for(u64 j=1;j<b2(sol.size());j++){
            x^=sol[lo(j)];
            SpanK<u64> I;bool ok=true;
            for(int i=0;i<r;i++)if(!I.add(u64(x>>(i*D))&b.mask)){ok=false;break;}
            if(!ok)continue;
            auto eq=base;
            for(int i=0;i<r;i++){
                T u=u64(x>>(i*D))&b.mask;
                eq.add(u);eq.add(u<<D);
            }
            T c=f.eval(j^(j>>1));
            if(!k){if(!eq.add(c))inc(ans,b3(2*D-eq.r));}
            else {
                U a=omega(k,I,eq,c),z=omega(k-1,I,eq,c);assert(a>=z);
                inc(ans,a-z);
            }
        }
        return ans;
    }
#include "k3_joint.inc"
    U count(int k,const vector<U>& sol,const Offset& f)const{
        Poly q(sol,f,N);assert(sol.size()<64);
        bool test=!k&&sol.size()>=12;
        if(k>0 && D<=32 && int(sol.size())>=(k==1?10:k==2?8:12)){
            bool lin=true;for(auto& u:q.pair)for(auto x:u)if(x)lin=false;
            if(lin){
                U a=joint(k,sol,q,f),b0=joint(k-1,sol,q,f);assert(a>=b0);
#ifdef COMPARE
                if(k<=2 && sol.size()<=11)assert(a-b0==explicitSum<u64>(k,sol,q));
#endif
                return a-b0;
            }
        }
#ifdef CHECK
        test=!k&&2*D-N.r<=64;
        for(auto& r:q.pair)for(auto x:r)if(x)test=false;
#endif
        if(test){
            U z=Mass(b,r,sol,N,q).count();
#ifdef CHECK
            if(sol.size()<=16)assert(z==(D<=32?explicitSum<u64>(k,sol,q):explicitSum<U>(k,sol,q)));
#endif
            return z;
        }
        return D<=32?explicitSum<u64>(k,sol,q):explicitSum<U>(k,sol,q);
    }
};

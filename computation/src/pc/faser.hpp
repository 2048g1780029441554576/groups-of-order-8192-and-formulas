#pragma once
#include "quadrik.hpp"
// Matrices on D = Sym², columns for the pullback by g.
struct Pull {
    w g,t[36]={};
    u v[8]={};
    Pull(const Quad& Q,w g0):g(g0){
        w gt=transpose(g,Q.d);
        for(int i=0;i<Q.d;i++)v[i]=col(g,Q.d,i);
        for(int j=0;j<Q.D;j++)t[j]=Q.multiply(col(gt,Q.d,Q.u0[j]),col(gt,Q.d,Q.u1[j]));
    }
    // q(gx) = a q(x). Elimination directly on the basis of admissible q.
    vector<z> fixed(const Quad& Q,const vector<z>& ker,w a)const{
        if(g==eye(Q.d)&&a==eye(Q.e))return ker;
        z im[128]={},src[128];
        vector<z> m;
        for(z q:ker){
            z y=0;
            for(int i=0;i<Q.e;i++){
                w x=Q.part(q,i);
                y^=z(applyCols(t,x))<<(Q.D*i);
                for(u b=col(a,Q.e,i);b;b&=b-1)y^=z(x)<<(Q.D*bit0(b));
            }
            while(y){
                int j=bit0(y);
                if(!im[j]){im[j]=y;src[j]=q;break;}
                y^=im[j];q^=src[j];
            }
            if(!y)m.push_back(q);
        }
        return m;
    }
};
struct Obj{
    const Quad& Q;
    const Pair& p;
    int d,e,D;
    u B[8][64]={},S[64]={};
    vector<z> ker;
    vector<z> shear;
    Obj(const Quad& q,const Input& x):Q(q),p(x.p),d(Q.d),e(Q.e),D(Q.D),ker(x.Q){
        for(int i=p.r*D;i<e*D;i++)ker.push_back(z(1)<<i);
        auto eval=[&](u a,u w0){
            w0&=(1u<<p.r)-1;return __builtin_parity(a&w0)+2*__builtin_parity((a>>p.r)&w0);
        };
        for(u i=0;i<(1u<<e);i++){
            S[i]=eval(p.S,i);
            for(int j=0;j<p.b;j++)B[j][i]=eval(p.v[j],i);
        }
        for(int i=0;i<p.r;i++)for(int j=0;j<d;j++){
            z y=0;
            for(int h=0;h<2;h++){
                if(S[1<<i]>>h&1)y^=z(1)<<(D*h+j);
                for(int l=0;l<d;l++)if(B[l][1<<i]>>h&1)y^=z(1)<<(D*h+Q.m[l][j]);
            }
            shear.push_back(y);
        }
    }
    z rot(z x,u c)const{
        z y=0;
        for(int i=0;i<2;i++)for(u b=col(c,2,i);b;b&=b-1)y^=z(Q.part(x,i))<<(D*bit0(b));
        return y;
    }
    // Word collection with actual entries of W and Z, including subtraction
    // of the second word for commutators and the chosen lift of a on M.
    z shift(z q,const Pull& P,w a)const{
        if(P.g==eye(d)&&a==eye(e))return 0;
        u rel[36]={};
        for(int i=0;i<e;i++)for(w x=Q.part(q,i);x;x&=x-1)rel[bit0(x)]|=1u<<i;
        auto collect=[&](u x,u y){
            u m=0,tag=0;
            for(;y;y&=y-1){
                int i=bit0(y);
                tag^=B[i][m];
                for(int j=d-1;j>=i;j--)if(x>>j&1){
                    u k=rel[Q.m[i][j]];
                    for(u b=x&(~1u<<j);b;b&=b-1)tag^=B[bit0(b)][k];
                    tag^=S[k&m];m^=k;
                }
                x^=1u<<i;
            }
            return pair{m,tag};
        };
        z out=0;
        for(int j=0;j<D;j++){
            int i=Q.u0[j],l=Q.u1[j];
            auto [m,z0]=collect(P.v[l],P.v[i]);
            if(i!=l){
                auto [m1,z1]=collect(P.v[i],P.v[l]);
                m^=m1;z0^=z1^S[m1&m];
            }
            u m2=0;
            for(u b=rel[j];b;b&=b-1){
                u val=col(a,e,bit0(b));z0^=S[m2&val];m2^=val;
            }
            assert(m2==m);
            if(z0&1)out|=z(1)<<j;
            if(z0&2)out|=z(1)<<(D+j);
        }
        return out;
    }
};
struct Stats {
    w calls=0,positive=0,direct=0,dual=0,lambda=0,sign=0,linear=0;
    int maxn=0,maxf=0;
    void append(const Stats& s){
        calls+=s.calls;positive+=s.positive;direct+=s.direct;dual+=s.dual;lambda+=s.lambda;
        sign+=s.sign;linear+=s.linear;maxn=max(maxn,s.maxn);maxf=max(maxf,s.maxf);
    }
};
struct Fiber{
    const Obj& o;
    const Pull& P;
    w a;
    u c;
    int e,D,n,f;
    vector<z> sol;
    Gauss<z,72> N;
    z term[13][128]={};
    Fiber(const Obj& x,const Pull& pp,w a0,u c0):o(x),P(pp),a(a0),c(c0),e(x.e),D(x.D),sol(P.fixed(o.Q,o.ker,a)){
        n=sol.size();f=0;
    }
    bool maybeFull()const{
        if(!n)return false;
        Gauss<u,6> span;
        for(z q:sol){
            u v[36]={};
            for(int j=0;j<e;j++)for(w y=o.Q.part(q,j);y;y&=y-1)v[bit0(y)]|=1u<<j;
            for(int j=0;j<D;j++)if(span.add(v[j])&&span.rank==e)return true;
        }
        return false;
    }
    void prepare(){
        for(z y:o.shear)N.add(o.rot(y,c));
        for(int i=0;i<2;i++)for(int j=0;j<D;j++)
            N.add((z(P.t[j])<<(D*i))^o.rot(z(1)<<(D*i+j),c));
        f=2*D-N.rank;
        for(int k=0;k<n;k++){
            z q=sol[k];
            for(int i=0;i<2;i++)for(int j=0;j<e;j++)
                term[i*e+j][k]=N.rem(z(o.Q.part(q,j))<<(D*i));
            term[2*e][k]=N.rem(o.shift(q,P,a));
        }
    }
    // Direct check does not assume additivity of the obstruction.
    z enumerate(bool verify)const{
        assert(n<32);
        z q=0,cc=0,p[12]={},ans=0;
        for(u i=1;i<(1u<<n);i++){
            int k=bit0(i);q^=sol[k];
            cc^=term[2*e][k];
            for(int j=0;j<2*e;j++)p[j]^=term[j][k];
            if(verify)assert(cc==N.rem(o.shift(q,P,a)));
            if(!o.Q.full(q,e))continue;
            Gauss<z,72> g;
            for(int j=0;j<2*e;j++)g.add(p[j]);
            if(!g.add(cc))plusEq(ans,z(1)<<(f-g.rank));
        }
        return ans;
    }
    z byLambda(const FullCount& full)const{
        z t[128],ans=0;
        copy_n(term[2*e],n,t);
        for(u a0=0;a0<(1u<<(2*e));a0++){
            if(a0)for(int j=0;j<n;j++)t[j]^=term[bit0(a0)][j];
            z rows[72]={};
            for(int k=0;k<n;k++)for(z y=t[k];y;y&=y-1)rows[bit0(y)]|=z(1)<<k;
            Rel g;for(int j=0;j<2*D;j++)g.add(rows[j]);
            plusEq(ans,full.count(g));
        }
        if(f>=2*e)return product(ans,z(1)<<(f-2*e));
        return exact(ans,z(1)<<(2*e-f));
    }
    z byDual(const FullCount& full)const{
        assert(f<=20);
        z rows[72][13]={},b[13]={};
        int free[72],l=0;
        for(int i=0;i<2*D;i++)if(!N.b[i])free[l++]=i;
        assert(l==f);
        for(int k=0;k<n;k++)for(int j=0;j<=2*e;j++)
            for(z y=term[j][k];y;y&=y-1)rows[bit0(y)][j]|=z(1)<<k;
        __int128 ans=0;
        for(u i=0;i<(1u<<f);i++){
            if(i)for(int j=0;j<=2*e;j++)b[j]^=rows[free[bit0(i)]][j];
            Rel g;for(int j=0;j<2*e;j++)g.add(b[j]);
            z v=full.count(g);
            if(!v)continue;
            if(g.add(b[2*e]))ans+=2*__int128(full.count(g))-__int128(v);
            else ans+=v;
        }
        assert(ans>=0);return z(ans);
    }
    z count(Stats& stats,bool test=false,int force=0){
        stats.calls++;
        if(!maybeFull())return 0;
        prepare();
        stats.maxn=max(stats.maxn,n);stats.maxf=max(stats.maxf,f);
        bool hasShift=false;
        for(int i=0;i<n;i++)hasShift|=term[2*e][i]!=0;
        stats.sign+=hasShift;
        if(test){
            for(int i=0;i<n;i++)for(int j=0;j<i;j++){
                assert(N.rem(o.shift(sol[i]^sol[j],P,a))==(term[2*e][i]^term[2*e][j]));
                stats.linear++;
            }
        }
        z v=0;
        int how=force?force:(n<=min(2*e,f)+e+1?1:f<=2*e?2:3);
        if(how==1){v=enumerate(test&&n<=9);stats.direct++;}
        else{
            FullCount full(o.Q,e,sol);
            if(how==2){v=byDual(full);stats.dual++;}
            else{v=byLambda(full);stats.lambda++;}
        }
        if(test && n<=14 && how!=1)assert(v==enumerate(false));
        if(test && (n<=12||e<=3) && (e<=3||stats.calls%89==1)){
            FullCount full(o.Q,e,sol);
            if(f<=10)assert(v==byDual(full));
            if(e<=4)assert(v==byLambda(full));
        }
        stats.positive+=v>0;
        return v;
    }
};

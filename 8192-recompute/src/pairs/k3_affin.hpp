#pragma once
#include "k3_action.hpp"
struct Offset{
    const Ring& b;int d,r,op;
    u32 g[8]{},Q[64]{},s[64]{},v[8][64]{},Y[4]{};
    bool triv;
    Offset(const SystemK& z,const MatrixK& G,const MatrixK& P,int rot):
        b(z.b),d(b.d),r(z.r),op(rot),triv(G==unitK(d)&&rot==0){
        if(triv)return;
        auto h=inverseK(P,r);
        for(int i=0;i<d;i++)EACH(j,G[i])g[lo(j)]|=b1(i);
        for(int i=0;i<r;i++)for(int l=0;l<2;l++){
            u32 u=part(z.p.b[i],l);
            s[b1(i)]|=(u>>8)<<l;
            EACH(j,u&255)v[lo(j)][b1(i)]|=b1(l);
        }
        for(u32 j=1;j<b1(r);j++){
            Q[j]=Q[j&(j-1)]^h[lo(j)];
            if(pop(j)==1)continue;
            s[j]=s[j&(j-1)]^s[j&-j];
            for(int i=0;i<d;i++)v[i][j]=v[i][j&(j-1)]^v[i][j&-j];
        }
        for(int i=1;i<4;i++){EACH(k,u32(i))Y[i]^=opcol(op,lo(k));}
    }
    U calc(U x)const{
        if(triv)return 0;
        u32 q[36]{};
        for(int j=0;j<r;j++){
            EACH(u,u64(x)&b.mask)q[lo(u)]|=b1(j);
            x>>=b.D;
        }
        struct Word{u32 a,w,z;};
        auto prod=[&](u32 l,u32 t){
            Word f{l,0,0};
            EACH(a,t){
                int i=lo(a);
                f.z^=v[i][f.w];
                u32 suffix=f.a&(~u32(0)<<i);f.a^=b1(i);
                u32 w=0;
                EACH(u,suffix){
                    int j=lo(u);
                    if(i!=j)f.z^=v[j][w];
                    u32 add=q[b.mon[i][j]];f.z^=s[w&add];w^=add;
                }
                f.z^=s[f.w&w];f.w^=w;
            }
            return f;
        };
        U ret=0;
        for(int i=0;i<b.D;i++){
            int u=b.x[i],w=b.y[i];
            auto l=prod(g[w],g[u]);Word rr{};
            if(u!=w)rr=prod(g[u],g[w]);
            EACH(z,q[i]){
                u32 m=Q[z&-z];rr.z^=s[rr.w&m];rr.w^=m;
            }
            assert(l.a==rr.a&&l.w==rr.w);
            EACH(z,Y[rr.z^l.z])ret|=b3(i+b.D*lo(z));
        }
        return ret;
    }
};
struct Poly{
    vector<U> lin;vector<vector<U>> pair;bool zero=true;
    Poly(const vector<U>& sol,const Offset& f,const SpanK<U>& N){
        if(f.triv)return;
        int n=sol.size();lin.resize(n);pair.resize(n);
        for(int j=0;j<n;j++){
            lin[j]=N.rem(f.calc(sol[j]));zero&=!lin[j];
            pair[j].resize(n);
            for(int k=0;k<j;k++){
                U x=N.rem(f.calc(sol[j]^sol[k]))^lin[j]^lin[k];
                pair[j][k]=pair[k][j]=x;zero&=!x;
            }
        }
    }
    U eval(u64 x)const{
        if(zero)return 0;
        U z=0;
        EACH(y,x){int i=lo(y);z^=lin[i]^app(pair[i].data(),y&(y-1));}
        return z;
    }
};

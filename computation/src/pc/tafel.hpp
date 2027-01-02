#pragma once
#include "spalten.hpp"
namespace Alt {
// D coordinates are values at vectors of weight one and two, in increasing
// numerical order. No cubic monomials or word collection are used.
struct Points{
    int d,D=0;
    w mask,ev[256]={},br[256][8]={};
    u v[36]={};
    int pos[256]={};
    Points(int n):d(n){
        for(u a=1;a<(1u<<d);a++)if(popcount(a)<=2){
            pos[a]=D;v[D]=a;ev[a]=w(1)<<D++;
        }
        mask=(w(1)<<D)-1;
        for(u a=1;a<(1u<<d);a++)if(popcount(a)>2){
            for(u b=a;b;b&=b-1){
                u x=b&-b;
                ev[a]^=ev[x];
                for(u y=b^x;y;y&=y-1)ev[a]^=ev[x]^ev[y&-y]^ev[x|(y&-y)];
            }
        }
        for(u x=0;x<(1u<<d);x++)for(int i=0;i<d;i++)br[x][i]=ev[x]^ev[x^(1u<<i)]^ev[1u<<i];
    }
    w part(z x,int i)const{return (x>>(i*D))&mask;}
    // h=2, fixed S and B, unknown q. Test the polar identity
    // (S+B(x))[x,y]_q + B(y)q(x) = 0 on the interpolation grid.
    vector<z> kernel(const Plane& p)const{
        Gauss<z,128> M;
        for(int i=0;i<D;i++){
            u x=v[i];
            for(int j=0;j<d;j++)for(int h=0;h<2;h++){
                z row=0;
                for(int l=0;l<p.r;l++){
                    u b=h?p.y[l]:p.x[l];
                    w q=(__builtin_parity(b&x)^((p.s[l]>>h)&1))?br[x][j]:0;
                    if(b>>j&1)q^=ev[x];
                    row|=z(q)<<(D*l);
                }
                M.add(row);
            }
        }
        return M.kernel(p.r*D);
    }
};
struct Image{
    w g;
    u gx[36]={};
    w actD[36]={};
    Image(const Points& t,w g0):g(g0){
        for(int i=0;i<t.D;i++){
            gx[i]=act(g,t.d,t.v[i]);
            for(w a=t.ev[gx[i]];a;a&=a-1)actD[bit0(a)]|=w(1)<<i;
        }
    }
};
// Upper bits of all scalar solutions can be evaluated simultaneously.
struct Square{
    const Points& t;
    int e;
    u rows[9][64]={}; // rows[d] = S
    explicit Square(const Points& t0,int e0):t(t0),e(e0){}
    Square(const Points& t0,const Plane& p):t(t0),e(p.r){
        for(int j=0;j<e;j++){
            for(int i=0;i<t.d;i++)rows[i][1<<j]=((p.x[j]>>i)&1)|(((p.y[j]>>i)&1)<<1);
            rows[t.d][1<<j]=p.s[j];
        }
        expand();
    }
    void expand(){
        for(int i=0;i<=t.d;i++)for(int j=1;j<(1<<e);j++)if(j&(j-1))
            rows[i][j]=rows[i][j&(j-1)]^rows[i][j&-j];
    }
    u S(u a)const{return rows[t.d][a];}
    u B(u x,u a)const{u h=0;for(;x;x&=x-1)h^=rows[bit0(x)][a];return h;}
    // Generate the square table r(x) from central bits zero on the grid.
    // Over M, (w,z)+(v,k)=(w+v,z+k+S(w&v)).
    struct Table{
        u q[256]={},r[256]={},low[8][8]={};
        void build(const Square& sq,z q0){
            auto& t=sq.t;int d=t.d;
            for(int i=0;i<sq.e;i++)for(w a=t.part(q0,i);a;a&=a-1)q[t.v[bit0(a)]]|=1u<<i;
            for(int i=0;i<d;i++){
                u y=1u<<i;
                low[i][i]=q[y];
                u sr[256]={},cross[256]={};
                for(int j=0;j<i;j++){
                    u a=1u<<j,m=low[i][j]=q[y]^q[a]^q[y^a];
                    sr[a]=sq.S(q[a]&q[y])^sq.S(q[a|y]&m)^sq.B(a|y,m)^sq.B(a,q[y]);
                    cross[a]=m;
                    for(u b=1;b<a;b++){
                        sr[a|b]=sr[b]^sr[a]^sq.S(cross[b]&m)^sq.B(b,m);
                        cross[a|b]=cross[b]^m;
                        q[a|b|y]=q[a|b]^q[y]^cross[a|b];
                        r[a|b|y]=r[a|b]^sr[a|b]^sq.S(q[a|b]&q[y])
                               ^sq.S(q[a|b|y]&cross[a|b])^sq.B(a|b|y,cross[a|b])^sq.B(a|b,q[y]);
                    }
                }
            }
        }
        u phi(u x,u y)const{
            u a=0;
            for(;x;x&=x-1)a^=applyCols(low[bit0(x)],y);
            return a;
        }
        void shift(const Square& sq,const Image& P,w a,u* out)const{
            auto& t=sq.t;
            for(int j=0;j<t.D;j++){
                u x=t.v[j],px=P.gx[j],h=r[px],val=0;
                for(u b=q[x];b;b&=b-1){
                    u k=col(a,sq.e,bit0(b));
                    h^=sq.S(val&k);val^=k;
                }
                assert(val==q[px]);
                if(x&(x-1)){
                    u l=phi(col(P.g,t.d,bit0(x)),col(P.g,t.d,topbit(x)));
                    h^=sq.S(l)^sq.B(px,l);
                }
                out[j]=h;
            }
        }
    };
};
}

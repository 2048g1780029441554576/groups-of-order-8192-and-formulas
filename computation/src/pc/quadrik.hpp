#pragma once
#include "block.hpp"
struct Quad {
    int d,e,D;
    int m[8][8]{},u0[36]{},u1[36]{},cub[8][8][8]{},K;
    w mask;
    Quad(int d0,int e0):d(d0),e(e0){
        assert(d>=2&&d<=8&&e>=2&&e<=7&&d+e<=11);
        D=0;
        auto put=[&](int i,int j){m[i][j]=m[j][i]=D;u0[D]=i;u1[D++]=j;};
        for(int i=0;i<d;i++)put(i,i);
        for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)put(i,j);
        K=0;
        for(int i=0;i<d;i++)for(int j=i;j<d;j++)for(int l=j;l<d;l++){
            int a[]={i,j,l};do{cub[a[0]][a[1]][a[2]]=K;}while(next_permutation(a,a+3));K++;
        }
        mask=(w(1)<<D)-1;
        assert(D*e<=127);
    }
    w part(z x,int i)const{return (x>>(i*D))&mask;}
    w multiply(u a,u b)const{
        w out=0;
        for(;a;a&=a-1)for(u y=b;y;y&=y-1)out^=w(1)<<m[bit0(a)][bit0(y)];
        return out;
    }
    bool full(z q,int r)const{
        Gauss<w,36> g;
        for(int i=0;i<r;i++)if(!g.add(part(q,i)))return false;
        return true;
    }
    // Linear obstruction to existence of the two coordinates.
    vector<z> kernel(const Pair& p)const{
        int r=p.r;
        Gauss<z,84> g;
        for(int h=0;h<2;h++){
            z eq[120]={};
            for(int j=0;j<D;j++){
                int a=u0[j],b=u1[j];
                auto add=[&](int k,u x){
                    for(u y=(x>>(r*h))&((1u<<r)-1);y;y&=y-1)eq[k]^=z(1)<<(D*bit0(y)+j);
                };
                add(cub[a][a][b],p.S);add(cub[a][b][b],p.S);
                for(int l=0;l<p.b;l++)add(cub[a][b][l],p.v[l]);
            }
            for(int i=0;i<K;i++)g.add(eq[i]);
        }
        return g.kernel(D*r);
    }
};
using Rel=Gauss<z,84>;
// Mobius on subspaces of the kernel of W* -> Sym². Only nonzero q.
struct FullCount{
    int n,e;
    vector<vector<z>> impose;
    FullCount(const Quad& Q,int r,const vector<z>& ker):n(ker.size()),e(r),impose(1<<r){
        for(int a=1;a<(1<<e);a++){
            z cond[36]={};
            for(int i=0;i<n;i++){
                w y=0;
                for(int j=a;j;j&=j-1)y^=Q.part(ker[i],bit0(j));
                for(;y;y&=y-1)cond[bit0(y)]|=z(1)<<i;
            }
            Rel g;
            for(int j=0;j<Q.D;j++)g.add(cond[j]);
            for(int j=0;j<n;j++)if(g.b[j])impose[a].push_back(g.b[j]);
        }
    }
    __int128 descend(int k,int m,int free,const Rel& p)const{
        if(p.rank==n)return 0;
        __int128 ans=(z(1)<<(n-p.rank))-1;
        for(;m>0;m--,free|=1<<m){
            int pivot=1<<(m-1);
            for(int i=free;;i=(i-1)&free){
                Rel g=p;
                for(z y:impose[pivot|i])g.add(y);
                ans-=(__int128(1)<<k)*descend(k+1,m-1,free,g);
                if(!i)break;
            }
        }
        return ans;
    }
    z count(const Rel& g={})const{
        auto a=descend(0,e,0,g);
        assert(a>=0 && z(a)<=(z(1)<<n));return z(a);
    }
};
struct Input{Pair p;w order;vector<z> Q;z cnt;int id;};

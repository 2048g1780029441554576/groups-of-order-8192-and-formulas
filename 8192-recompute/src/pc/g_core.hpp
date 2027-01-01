#pragma once
#include "faser.hpp"
#include "rang.hpp"
namespace G {
using namespace Alt;
// Lower block with prescribed rows in a submodule of the retained dual.
struct Weighted{w mat;z size;};
vector<Weighted> append(int n,w a,int k,vector<u> rows){
    if(k==0)return {{a,1}};
    assert(n+k<=8);
    int s=rows.size();
    u decode[256]={},code[256]={};
    for(int i=0;i<(1<<s);i++){
        auto v=applyCols(rows.data(),i);
        decode[i]=v;code[v]=i;
    }
    w d=0;
    for(int i=0;i<s;i++){
        u v=act(transpose(a,n),n,rows[i]);
        assert(decode[code[v]]==v);
        d|=w(code[v])<<(s*i);
    }
    vector<Weighted> out;
    // lower(s+k,s,d^t) uses arbitrary rows in the coordinates of the submodule.
    for(auto h:lower(s+k,s,transpose(d,s))){
        w t=transpose(h.mat,s+k);
        w gt=0;
        for(int i=0;i<n;i++)gt|=w(col(transpose(a,n),n,i))<<((n+k)*i);
        for(int i=0;i<k;i++){
            u row=col(t,s+k,s+i);
            gt|=w(decode[row&((1u<<s)-1)]|((row>>s)<<n))<<((n+k)*(i+n));
        }
        out.push_back({transpose(gt,n+k),h.weight});
    }
    return out;
}
struct Extra{w K;u pi;w size;};
vector<Extra> extra[7];
void prepare(){
    readgl();
    for(int k=0;k<=6;k++){
        z tot=0;
        for(auto& c:glclasses[k]){
            Gauss<u,8> m;
            w kt=transpose(c.mat,k);
            for(int i=0;i<k;i++)m.add(col(kt,k,i)^(1u<<i));
            bool seen[64]={};
            for(u x=0;x<(1u<<k);x++)if(!seen[x]&&m.rem(x)==x){
                vector<u> orbit={x};seen[x]=true;
                for(u i=0;i<orbit.size();i++)for(w a:c.commute){
                    u y=m.rem(act(transpose(a,k),k,orbit[i]));
                    if(!seen[y]){orbit.push_back(y);seen[y]=true;}
                }
                w size=product(c.size,orbit.size()<<m.rank);
                extra[k].push_back({c.mat,x,size});tot+=size;
            }
        }
        assert(tot==(gl(k)<<k));
    }
}
struct Sum{
    const Quad& Q;
    const Pull& P;
    Family& F;
    Big N;
    int r,D;
    Sum(const Quad& q,const Pull& p,Family& f):Q(q),P(p),F(f),r(f.r),D(Q.D){
        for(int j=0;j<D;j++)N.add(P.t[j]^(w(1)<<j));
    }
    z omega(int k,bool test=false)const{
        if(k<0)return 0;
        z total=0;
        for(auto& a:extra[k]){
            Quotient M;M.b=N;
            for(int j=0;j<k;j++)for(int i=0;i<D;i++){
                z x=z(P.t[i])<<((j+1)*D);
                for(u v=(col(a.K,k,j)<<1)|((a.pi>>j)&1);v;v&=v-1)x^=z(1)<<(D*bit0(v)+i);
                M.b.add(x);
            }
            M.finish((k+1)*D);
            Pencil W(F,(k+1)*r,M.f);
            for(int i=0;i<F.n;i++){
                for(int j=0;j<r;j++){
                    z x=Q.part(F.mats[i],j);
                    for(int b=0;b<=k;b++)W.ts[b*r+j][i]=M(x<<(D*b));
                }
                W.ts[(k+1)*r][i]=0;
            }
            plusEq(total,product(a.size,W.sum(test)));
        }
        return exact(total,gl(k)<<k);
    }
};
}

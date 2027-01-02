#include <immintrin.h>
#include "g_core.hpp"
namespace G{
u flip(u v){return ((v&0x55)<<1)^((v&0xaa)>>1);}
u polar(u x,u y){return parity(x&flip(y));}
u shape(u v){return parity(v&(v>>1)&0x55);}
vector<Representative> forms(int r,bool inside){
    assert(r<=4);
    vector<w> group;
    for(w a=0;a<(w(1)<<(r*r));a++){
        if(inside&&col(transpose(a,r),r,0)!=1)continue;
        bool ok=true;
        for(int i=1;i<r&&ok;i++)for(int j=0;j<i;j++)
            if(polar(col(a,r,i),col(a,r,j))!=u((i^j)==1)){ok=false;break;}
        if(ok)group.push_back(a);
    }
    assert(group.size()==(r==4?720:6)/(inside?(1u<<r)-1:1));
    set<w> seen;vector<Representative> ans;
    for(w a:group)if(!seen.count(a)){
        w len=0;
        for(w h:group)len+=seen.insert(times(times(h,a,r),inv(h,r),r)).second;
        ans.push_back({a,len});
    }
    assert(seen.size()==group.size());return ans;
}
struct Geometry{
    Quad Q;
    int d,e,r,k,D,c,s;
    w mask;
    z q0=0;
    Geometry(int d0,int e0,int r0,int c0):Q(d0,e0),d(d0),e(e0),r(r0),k(e-r),D(Q.D),c(c0),s(r+(c!=0)){
        for(int i=0;i<r;i++)q0|=z(1)<<(i*D+Q.m[c][i]);
        mask=Q.mask;
        for(int i=0;i<d;i++)mask^=w(1)<<Q.m[c][i];
    }
    vector<z> base()const{
        vector<z> sol={q0};
        for(int i=D*r;i<D*e;i++)sol.push_back(z(1)<<i);
        return sol;
    }
    // f_i are forms on R. f_{g v} H = f_v on R.
    vector<u> maps(const Pull& P,w H)const{
        Gauss<u,24> G;
        assert(d*k<=24);
        for(int i=0;i<d;i++)for(int j=r;j<e;j++){
            u row=1u<<(i*k+j-r);
            if(i!=c)for(u y=P.v[i];y;y&=y-1)row^=(col(H,e,j)>>r)<<(k*bit0(y));
            G.add(row);
        }
        return G.kernel(d*k);
    }
    struct Layer{
        const Geometry& a;
        const Pull& P;
        w H;
        u S;
        u f[8]={};
        u shear[8]={};
        Layer(const Geometry& a0,const Pull& p,w h,u sig,u bits):a(a0),P(p),H(h),S(sig){
            auto [d,e,r,k]=tuple{a.d,a.e,a.r,a.k};
            for(int i=0;i<d;i++)f[i]=((bits>>(i*k))&((1u<<k)-1))<<r;
            for(int i=0;i<d;i++)if(i!=a.c){
                u v=applyCols(f,P.v[i]),m=0;
                for(int j=0;j<r;j++)m|=parity(v&col(H,e,j))<<j;
                shear[i]=act(H,e,flip(m))&((1u<<r)-1);
                for(int j=0;j<r;j++)assert(polar(shear[i],col(H,e,j)&((1u<<r)-1))==parity(v&col(H,e,j)));
            }
        }
        vector<z> solutions(const vector<z>& sol)const{
            auto& Q=a.Q;
            z im[120]={},src[120];
            vector<z> out;
            for(z q:sol){
                z v=0;
                for(int j=a.r;j<a.e;j++)for(w t=Q.part(q,j)&a.mask;t;t&=t-1){
                    int i=Q.u0[bit0(t)],l=Q.u1[bit0(t)];
                    if(S>>j&1)v^=(z(1)<<Q.cub[i][i][l])^(z(1)<<Q.cub[i][l][l]);
                    for(int b=0;b<a.d;b++)if(f[b]>>j&1)v^=z(1)<<Q.cub[b][i][l];
                }
                while(v){
                    int b=bit0(v);
                    if(!im[b]){im[b]=v;src[b]=q;break;}
                    v^=im[b];q^=src[b];
                }
                if(!v)out.push_back(q);
            }
            return out;
        }
        w correction(z q)const{
            if(P.g==eye(a.d)&&H==eye(a.e))return 0;
            auto& Q=a.Q;
            u rel[36]={};
            for(int j=a.r;j<a.e;j++)for(w v=Q.part(q,j)&a.mask;v;v&=v-1)
                rel[bit0(v)]|=1u<<j;
            auto collect=[&](u x,u y){
                u m=0,t=0;
                for(;y;y&=y-1){
                    int i=bit0(y);t^=f[i]&m;
                    for(int j=a.d-1;j>=i;j--)if(x>>j&1){
                        u v=rel[Q.m[i][j]];
                        t^=applyCols(f,x&(~1u<<j))&v;
                        t^=S&v&m;m^=v;
                    }
                    x^=1u<<i;
                }
                return pair(m,t);
            };
            w out=0;
            for(w x=a.mask;x;x&=x-1){
                int j=bit0(x),l=Q.u1[j],i=Q.u0[j];
                auto [m,t]=collect(P.v[l],P.v[i]);
                if(i!=l){
                    auto [m1,t1]=collect(P.v[i],P.v[l]);
                    m^=m1;t^=t1^(S&m1&m);
                }
                u rhs=0;
                for(u v=rel[j];v;v&=v-1){
                    u y=col(H,a.e,bit0(v));
                    t^=S&rhs&y;rhs^=y;
                }
                assert(m==rhs);
                if(parity(t))out^=w(1)<<j;
            }
            return out;
        }
        z count(const vector<z>& sol,const vector<u>& sig,bool test)const{
            auto& Q=a.Q;
            auto v=solutions(sol);
            Family F(a.e,a.D,v);
            if(!F.nonempty())return 0;
            Quotient M;
            for(int i=0;i<a.D;i++)M.b.add((w(1)<<i)^(P.t[i]&a.mask&-w((a.mask>>i)&1)));
            for(int j=a.r;j<a.e;j++)for(int i=0;i<a.d;i++)if(i!=a.c){
                w x=w((S>>j)&1)<<i;
                for(int l=0;l<a.d;l++)if(f[l]>>j&1)x^=w(1)<<Q.m[i][l];
                M.b.add(x);
            }
            w shift=0;
            for(int i=0;i<a.d;i++){
                u y=shear[i];
                shift^=w(shape(y)^parity(y&sig[0]))<<i;
                for(int l=0;l<i;l++)shift^=w(polar(y,shear[l]))<<Q.m[l][i];
            }
            int prev=M.b.rank;
            for(u s:sig){
                w x=0;
                for(int i=0;i<a.d;i++)x|=w(parity((s^sig[0])&shear[i]))<<i;
                M.b.add(x);
            }
            int gain=M.b.rank-prev;
            assert(sig.size()%(1u<<gain)==0);
            M.finish(a.D);
            Pencil W(F,a.k,M.f);
            for(int i=0;i<F.n;i++){
                for(int j=0;j<a.k;j++)W.ts[j][i]=M(Q.part(v[i],a.r+j));
                W.ts[a.k][i]=M(correction(v[i])^(Q.part(v[i],0)?shift:0));
                if(test&&F.n<=13)for(int j=0;j<i;j++)
                    assert(M(correction(v[i]^v[j])^(Q.part(v[i]^v[j],0)?shift:0))==(W.ts[a.k][i]^W.ts[a.k][j]));
            }
            // sum over the refinements = |sig| times fixed number after projection
            return product(sig.size(),W.sum(test));
        }
    };
    bool valid(u t,w H)const{
        for(int j=0;j<e;j++){
            u y=col(H,e,j);
            if((parity(y&t)^shape(y&((1u<<r)-1)))!=((t>>j)&1))return false;
        }
        return true;
    }
    z count(w g,w H,const vector<z>& raw,bool test,w& cases)const{
        Pull P(Q,g);
        auto sol=P.fixed(Q,raw,H);
        if(!Family(e,D,sol).nonempty())return 0;
        auto y=maps(P,H);
        z ans=0;
        for(u t=0;t<(1u<<e);t+=1u<<r){
            vector<u> sig;
            for(u s=t;s<t+(1u<<r);s++)if(valid(s,H))sig.push_back(s);
            if(sig.empty())continue;
            // Transvektionen aus den Zentralisatoren, die t und die
            // festgehaltenen Koordinaten der Normalform erhalten.
            vector<vector<u>> actions;
            auto add=[&](auto map){
                vector<u> a;
                for(auto x:y)a.push_back(x^map(x));
                if(*max_element(a.begin(),a.end())&&find(actions.begin(),actions.end(),a)==actions.end())actions.push_back(a);
            };
            if(y.size()>=3){
                w gt=transpose(g,d),ht=transpose(H,e);
                for(u v=1u<<s;v<(1u<<d);v+=1u<<s)if(act(g,d,v)==v)
                    for(u m=1;m<(1u<<d);m++)if(!parity(v&m)&&act(gt,d,m)==m){
                        add([&](u x){
                            u q=0;for(u a=v;a;a&=a-1)q^=x>>(bit0(a)*k);
                            q&=(1u<<k)-1;
                            for(u a=m&~(1u<<c);a;a&=a-1)x^=q<<(bit0(a)*k);
                            return x;
                        });
                    }
                for(u v=1u<<r;v<(1u<<e);v+=1u<<r)if(!parity(t&v)&&act(H,e,v)==v)
                    for(u m=1u<<r;m<(1u<<e);m+=1u<<r)if(!parity(v&m)&&act(ht,e,m)==m){
                        add([&](u x){
                            for(int l=0;l<d;l++)if(parity((x>>(k*l))&(v>>r)))x^=(m>>r)<<(k*l);
                            return x;
                        });
                    }
            }
            int a=y.size();assert(a<=20);
            vector<u> all(1u<<a);
            u mask=0;Gauss<u,24> G;
            for(u x:y)G.add(x);
            for(int j=0;j<24;j++)if(G.b[j])mask|=1u<<j;
            assert(G.rank==a);
            auto idx=[&](u x){return _pext_u32(x,mask);};
            for(u i=0,x=0;i<all.size();i++){if(i)x^=y[bit0(i)];all[idx(x)]=x;}
            vector<vector<u>> perm;
            for(auto& col:actions){
                vector<u> h(1u<<a);
                for(u i=0,x=0,delta=0;i<h.size();i++){
                    if(i){x^=y[bit0(i)];delta^=col[bit0(i)];}
                    assert(all[idx(x^delta)]==(x^delta));h[idx(x)]=idx(x^delta);
                }
                perm.push_back(move(h));
            }
            vector<bool> seen(1u<<a);
            for(u i=0;i<all.size();i++)if(!seen[i]){
                vector<u> q={i};seen[i]=true;
                for(u j=0;j<q.size();j++)for(auto& h:perm){
                    u x=h[q[j]];if(!seen[x]){seen[x]=true;q.push_back(x);}
                }
                cases+=q.size();
                Layer v(*this,P,H,t,all[i]);
                z subtotal=v.count(sol,sig,test);
                if(getenv("AUDIT")&&q.size()>1){
                    Layer v2(*this,P,H,t,all[q.back()]);assert(v2.count(sol,sig,test)==subtotal);
                }
                plusEq(ans,product(q.size(),subtotal));
            }
        }
        return ans;
    }
    z go(int step,bool test)const{
        z tot=0,ord=0;
        auto raw=base();
        w cases=0,blocks=0;
        for(auto [a,wt]:forms(r,!c)){
            w g0=0;
            for(int j=0;j<r;j++)g0|=w(col(a,r,j))<<(s*j);
            if(c)g0|=w(1)<<(c*s+c);
            auto gs=lower(d,s,g0),hs=lower(e,r,a);
            int k0=gs.size()*hs.size();
            z tsum=0;
            #pragma omp parallel for schedule(dynamic,1) reduction(+:cases)
            for(int i=0;i<k0;i+=step){
                auto [g,v]=gs[i/hs.size()];auto [h,u0]=hs[i%hs.size()];
                z local=product(product(v,u0),count(g,h,raw,test,cases));
                #pragma omp critical
                plusEq(tsum,local);
            }
            plusEq(tot,product(tsum,wt));
            plusEq(ord,product(wt,product(blockOrder(d,s),blockOrder(e,r))));
            blocks+=k0;
        }
        cout<<r<<" "<<c<<" "<<blocks<<" "<<cases<<" "<<str(tot)<<" "<<str(ord)<<endl;
        return step==1?exact(tot,ord):0;
    }
};
}
using namespace G;
int main(int argc,char**argv){
    assert(argc>=4);G::prepare();
    int d=atoi(argv[1]),e=atoi(argv[2]),step=atoi(argv[3]);
    double st=omp_get_wtime();
    z tot=0;
    for(int r=2;r<=min(d,e);r+=2)for(int c:{0,r})if(c<d)
        plusEq(tot,Geometry(d,e,r,c).go(step,argc>4));
    cerr<<"Symp "<<d<<" "<<e<<" "<<str(tot)<<" "<<omp_get_wtime()-st<<endl;
}

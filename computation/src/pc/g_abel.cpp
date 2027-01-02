#include "g_core.hpp"
namespace G{
struct Flag{
    int d,e,s,b,r; // r=1+dim L
    u C,l,A,H;
    vector<u> U,L;
    w f[6]={};
    z mass() const {
        int n=s+L.size()-U.size();
        return product(product(product((H&2)?2:1,blockOrder(n-s+U.size(),U.size())),z(1)<<((b-n)*L.size())),blockOrder(d,b));
    }
    template<class Fun>void classes(Fun go)const{
        int k=L.size()-U.size(),n=s+k;
        z total=0;
        for(int t=0;t<2;t++)if(H>>t&1){
            w h=t?transpose(13,2):eye(s);
            for(auto p:append(s,h,k,U))for(auto q:append(n,p.mat,b-n,L))
                for(auto g:lower(d,b,q.mat)){
                    z size=product(product(p.size,q.size),g.weight);
                    total+=size;
                    go(g.mat,size);
                }
        }
        assert(total==mass());
    }
    w wmap(w g)const{
        w invg=transpose(inv(g,d),d);
        assert(act(invg,d,C)==C);
        u ll=act(invg,d,l);assert(ll==l||ll==(l^C));
        u table[256]={};
        for(int j=0;j<(1<<(r-1));j++)table[applyCols(L.data(),j)]=j;
        w a=1;
        for(int i=0;i<r;i++){
            u x=act(invg,d,i?L[i-1]:A)^(i?0:A);
            assert(applyCols(L.data(),table[x])==x);
            a|=w(table[x])<<(i*r+1);
        }
        return a;
    }
    vector<z> kernel(const Quad& Q)const{
        auto term=[&](u a,int t){
            z v=0;
            for(;a;a&=a-1)v^=z(1)<<Q.cub[bit0(a)][Q.u0[t]][Q.u1[t]];
            return v;
        };
        Gauss<z,120> dC;
        for(int t=0;t<Q.D;t++){
            int i=Q.u0[t],j=Q.u1[t];
            dC.add(term(C,t)^(z(1)<<Q.cub[i][i][j])^(z(1)<<Q.cub[i][j][j]));
        }
        w form=Q.multiply(l,l^C);assert(form);
        z pivot[120]={},src[120];
        vector<z> ans;
        for(int j=0;j<r;j++)for(int t=0;t<(j?Q.D:1);t++){
            w row=j?w(1)<<t:form;
            z q=z(row)<<(Q.D*j),x=0;
            for(w v=row;v;v&=v-1)x^=term(j?L[j-1]:A,bit0(v));
            x=dC.rem(x);
            while(x){
                int k=bit0(x);
                if(!pivot[k]){pivot[k]=x;src[k]=q;break;}
                x^=pivot[k];q^=src[k];
            }
            if(!x)ans.push_back(q);
        }
        return ans;
    }
    z count(int step,bool test,w& cases,w& used,int& maxdim)const{
        Quad Q(d,r==1?2:r);
        auto sol=kernel(Q);
        if(sol.empty())return 0;
        maxdim=sol.size();
        if(sol.size()>62){cerr<<"zu gross "<<d<<" "<<e<<" "<<r<<" "<<sol.size()<<endl;abort();}
        Family all(r,Q.D,sol);if(!all.nonempty())return 0;
        z total=0;
        // Pull::fixed uses e for the number of columns.
        Q.e=r;
        classes([&](w g,z weight){
            if(cases++%step)return;
            Pull P(Q,g);
            auto v=P.fixed(Q,sol,wmap(g));
            Family F(r,Q.D,v);
            if(!F.nonempty())return;
            used++;
            Sum Z(Q,P,F);
            for(int j=0;j<d;j++){
                Z.N.add(Q.multiply(1u<<j,(1u<<j)^C));
                for(u y:L)Z.N.add(Q.multiply(1u<<j,y));
            }
            Z.N.add(Q.multiply(C,A));
            z hi=Z.omega(e-r,test),lo=Z.omega(e-r-1,test);
            assert(hi>=lo);plusEq(total,product(hi-lo,weight));
        });
        if(step!=1)return 0;
        if(!total || total%mass()){
            cerr<<"Rest "<<d<<" "<<e<<" "<<C<<" "<<A<<" L ";for(u a:L)cerr<<a<<" ";cerr<<str(total)<<" / "<<str(mass())<<endl;
            abort();
        }
        return exact(total,mass());
    }
};
vector<Flag> flags(int d,int e){
    vector<Flag> out;
    for(int s=1;s<=2;s++)for(u um:{1u,3u,5u,9u,15u}){
        if((s==1&&um>3)||um==9)continue;
        vector<u> U;Gauss<u,8> span;
        for(u i=1;i<(1u<<s);i++)if((um>>i&1)&&span.add(i))U.push_back(i);
        for(int k=0;k+s<=d&&k+span.rank<e;k++){
            int n=s+k;
            for(u a=0;a<=(1u<<s);a++){
                bool newA=a==(1u<<s);
                if(newA&&n==d)continue;
                if(!newA&&span.rem(a)!=a)continue;
                u H=1;
                if(s==2&&um!=5){
                    u image=span.rem(act(13,2,a&3));
                    if(!newA&&image<a)continue;
                    if(newA||image==a)H|=2;
                }
                Flag p{d,e,s,n+newA,1+k+span.rank,u(s-1),1u<<(s-1),newA?1u<<n:a,H,U,U};
                for(int j=0;j<k;j++)p.L.push_back(1u<<(s+j));
                out.push_back(p);
            }
        }
    }
    return out;
}
}
using namespace G;
int main(int argc,char**argv){
    assert(argc>=4);G::prepare();
    int d=atoi(argv[1]),e=atoi(argv[2]),step=atoi(argv[3]);
    double st=omp_get_wtime();
    auto V=flags(d,e);w cases=0,used=0;z tot=0;int mx=0;
    #pragma omp parallel for schedule(dynamic)
    for(int i=0;i<int(V.size());i++){
        auto &p=V[i];w ca=0,us=0;int m=0;
        z v=p.count(step,argc>4,ca,us,m);
        #pragma omp critical
        {
            cout<<i<<" "<<p.C<<" "<<p.l<<" "<<p.A<<" "<<p.r<<" "<<p.b<<" "<<p.H<<" "<<str(p.mass())<<" "<<ca<<" "<<us<<" "<<m<<" "<<str(v)<<endl;
            plusEq(tot,v);cases+=ca;used+=us;mx=max(mx,m);
        }
    }
    cerr<<"flags "<<V.size()<<" classes "<<cases<<" used "<<used<<" peak "<<mx<<" elapsed "<<omp_get_wtime()-st<<endl;
    if(step==1)cerr<<"Modul "<<d<<" "<<e<<" "<<str(tot)<<endl;
}

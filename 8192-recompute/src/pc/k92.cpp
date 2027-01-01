#include "wide.hpp"
#include "../core/ganz.hpp"
struct Quad {
    int d,e,D;
    int m[9][9]{},u0[45]{},u1[45]{},cub[9][9][9]{},K;
    w mask;
    Quad(int d0,int e0):d(d0),e(e0){
        assert(d>=2&&d<=9&&e>=2&&e<=7&&d+e<=11);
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
};
// Matrices on D = Sym², columns for the pullback by g.
struct Pull {
    z g;w t[45]={};
    u v[9]={};
    Pull(const Quad& Q,z g0):g(g0){
        z gt=transpose(g,Q.d);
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
namespace Alt {
using sw=__int128_t;
template<typename T,int size>struct Upper{
    T m[size]{};
    int rank=0;
    bool add(T x){
        while(x){
            int k=topbit(x);assert(k<size);
            if(!m[k]){m[k]=x;rank++;return true;}
            x^=m[k];
        }
        return false;
    }
    T reduce(T x)const{
        T a=0;
        while(x){
            int j=topbit(x);
            if(m[j])x^=m[j];
            else {T k=T(1)<<j;a|=k;x^=k;}
        }
        return a;
    }
    vector<T> kernel(int n)const{
        vector<T> a;
        for(int i=0;i<n;i++)if(!m[i]){
            T x=T(1)<<i;
            for(int j=i+1;j<n;j++)if(parity(x&m[j]))x|=T(1)<<j;
            a.push_back(x);
        }
        return a;
    }
};
using Small=Upper<w,64>;
using Big=Upper<z,128>;
// q ranges over an n-dimensional space of r by width matrices.
// constraint vectors use coefficient coordinates (one bit per basis matrix).
struct Family{
    int n,r,width;
    w mask;
    const vector<z>& mats;
    vector<vector<w>> forbid;
    Family(int r0,int w0,const vector<z>& v):n(v.size()),r(r0),width(w0),mask((w(1)<<width)-1),mats(v){
        assert(r<=7&&n<=64&&width<=45&&r*width<=127);
    }
    bool full(z q)const{
        Upper<w,45> g;
        for(int i=0;i<r;i++,q>>=width)if(!g.add(w(q)&mask))return false;
        return true;
    }
    bool potential()const{
        if(!n)return false;
        w rows[7][45]={};
        for(int j=0;j<n;j++)for(int i=0;i<r;i++)
            for(w x=(mats[j]>>(width*i))&mask;x;x&=x-1)rows[i][bit0(x)]|=w(1)<<j;
        Upper<u,7> b;
        for(int k=0;k<width;k++){
            u v[64]={};
            for(int i=0;i<r;i++)for(w x=rows[i][k];x;x&=x-1)v[bit0(x)]|=1u<<i;
            for(int j=0;j<n;j++)if(b.add(v[j])&&b.rank==r)return true;
        }
        return false;
    }
    void setup(){
        if(!forbid.empty())return;
        forbid.resize(1<<r);
        for(int p=1;p<(1<<r);p++){
            w eq[45]={};
            for(int j=0;j<n;j++){
                w y=0;
                for(int l=p;l;l&=l-1)y^=w(mats[j]>>(width*bit0(l)))&mask;
                for(;y;y&=y-1)eq[bit0(y)]|=w(1)<<j;
            }
            Small g;
            for(int k=0;k<width;k++)if(g.add(eq[k]))forbid[p].push_back(eq[k]);
        }
    }
    // Reduced bases with increasing highest pivot. Subtract the zero map
    // up front. Stop as soon as the kernel of all conditions is trivial.
    sw mob(const Small& q,int a=0,int prev=0,int piv=0)const{
        if(q.rank==n)return 0;
        sw ans=(sw(1)<<(n-q.rank))-1;
        for(int j=prev;j<r;j++){
            int b=(1<<j),f=(b-1)^piv;
            for(int k=f;;k=(k-1)&f){
                Small x=q;
                for(w row:forbid[k+b])x.add(row);
                ans-=(sw(1)<<a)*mob(x,a+1,j+1,piv+b);
                if(!k)break;
            }
        }
        return ans;
    }
    z count(const Small& q={})const{
        sw v=mob(q);assert(v>=0);return z(v);
    }
    bool nonempty(){
        if(!potential())return false;
        for(auto v:mats)if(full(v))return true;
        if(n<10){
            for(int i=1;i<(1<<n);i++)if(full(applyCols(mats.data(),i)))return true;
            return false;
        }
        setup();return count()>0;
    }
};
struct Quotient{
    Big b;
    z val[128]={};
    int f=0;
    void finish(int m){
        assert(m<=127);
        for(int j=0;j<m;j++){
            if(!b.m[j])val[j]=z(1)<<f++;
            else val[j]=applyCols(val,b.m[j]^(z(1)<<j));
        }
        assert(f==m-b.rank);
    }
    z operator()(z x)const{return applyCols(val,x);}
};
struct Pencil {
    // M(q) times free parameters, plus shift. All projected to the quotient.
    Family &F;
    int n,u0,f;
    z ts[25][64];
    Pencil(Family& F0,int l,int ff):F(F0),n(F.n),u0(l),f(ff){
        assert(l<=24 && f+n<126);
    }
    z direct()const{
        z q=0,y[25]={},ans=0;
        for(u v=1;v<(1u<<n);v++){
            int j=bit0(v);q^=F.mats[j];
            for(int i=0;i<=u0;i++)y[i]^=ts[i][j];
            if(!F.full(q))continue;
            Big b;for(int i=0;i<u0;i++)b.add(y[i]);
            if(!b.add(y[u0]))ans+=z(1)<<(f-b.rank);
        }
        return ans;
    }
    z param()const{
        z ans=0,x[64];copy_n(ts[u0],n,x);
        for(int k=0;k<(1<<u0);k++){
            if(k)for(int j=0;j<n;j++)x[j]^=ts[bit0(k)][j];
            w eq[128]={};
            for(int i=0;i<n;i++)for(z v=x[i];v;v&=v-1)eq[bit0(v)]^=w(1)<<i;
            Small q;
            for(int j=0;j<f;j++)q.add(eq[j]);
            ans+=F.count(q);
        }
        if(f>=u0)return product(ans,z(1)<<(f-u0));
        return exact(ans,z(1)<<(u0-f));
    }
    z fourier()const{
        // Only the occupied dual directions have to be visited.
        w row[24][25]={};
        assert(f<=24);
        for(int i=0;i<=u0;i++)for(int j=0;j<n;j++)
            for(z y=ts[i][j];y;y&=y-1)row[bit0(y)][i]^=w(1)<<j;
        sw ans=0;
        w curr[25]={};
        for(u y=0;y<(1u<<f);y++){
            if(y)for(int i=0;i<=u0;i++)curr[i]^=row[bit0(y)][i];
            Small q;
            for(int i=0;i<u0;i++)q.add(curr[i]);
            sw v=F.count(q);
            if(v&&q.add(curr[u0]))v=2*sw(F.count(q))-v;
            ans+=v;
        }
        assert(ans>=0);return z(ans);
    }
    z sum(bool test=false){
        if(!n)return 0;
        if(n<=min(f,u0)+F.r+1&&n<=17){
            z v=direct();
            if(test && min(f,u0)<=6){
                F.setup();assert(v==(u0<f?param():fourier()));
            }
            return v;
        }
        F.setup();
        z v=f<=u0?fourier():param();
        if(test&&n<=12)assert(v==direct());
        return v;
    }
};
}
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
        auto m=transpose(gt,n+k);assert(!(m>>64));out.push_back({w(m),h.weight});
    }
    return out;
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
namespace G {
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
    w wmap(z g)const{
        z invg=transpose(inv(g,d),d);
        assert(act(invg,d,C)==C);
        u ll=act(invg,d,l);assert(ll==l||ll==(l^C));
        u table[512]={};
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
            wide v=0;
            for(;a;a&=a-1)v^=wide(1)<<Q.cub[bit0(a)][Q.u0[t]][Q.u1[t]];
            return v;
        };
        Gauss<wide,165> dC;
        for(int t=0;t<Q.D;t++){
            int i=Q.u0[t],j=Q.u1[t];
            dC.add(term(C,t)^(wide(1)<<Q.cub[i][i][j])^(wide(1)<<Q.cub[i][j][j]));
        }
        w form=Q.multiply(l,l^C);assert(form);
        wide pivot[165]={};z src[165];
        vector<z> ans;
        for(int j=0;j<r;j++)for(int t=0;t<(j?Q.D:1);t++){
            w row=j?w(1)<<t:form;
            z q=z(row)<<(Q.D*j);wide x=0;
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
        classes([&](z g,z weight){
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
// Für e=r=2 entfallen Radikal, Scherung und Versatz.
z sym(int d,int step){
    Quad Q(d,2);z sum=0;
    for(int c:{0,2})if(c<d){
        int b=c?3:2;
        z total=0,ord=0;
        for(u a=1;a<16;a++){
            if(!inv(a,2)||(!c&&col(transpose(a,2),2,0)!=1))continue;
            int fixed=0;
            for(u s=0;s<4;s++){
                bool ok=true;
                for(int i=0;i<2;i++){
                    u y=col(a,2,i);
                    if((parity(y&s)^(y==3))!=int(s>>i&1))ok=false;
                }
                fixed+=ok;
            }
            z g0=0;for(int j=0;j<2;j++)g0|=z(col(a,2,j))<<(b*j);
            if(c)g0|=z(1)<<8;
            auto v=lower(d,b,g0);
            plusEq(ord,blockOrder(d,b));
            for(size_t i=0;i<v.size();i+=step){
                auto [g,wt]=v[i];Pull P(Q,g);
                Gauss<w,45> red;
                for(int j=0;j<d;j++)red.add(w(1)<<Q.m[c][j]);
                for(int j=0;j<Q.D;j++)red.add(P.t[j]^(w(1)<<j));
                plusEq(total,product(wt,z(fixed)<<(Q.D-red.rank)));
            }
        }
        if(step==1)plusEq(sum,exact(total,ord));
    }
    return sum;
}
int main(int argc,char** argv){
    prepare();
    int step=stoi(argv[1]);
    for(int i=2;i<argc;i++){
        int d=stoi(argv[i]);assert(d>=3&&d<=9);
        z x=0;w ca=0,us=0;int m=0;
        for(auto& p:flags(d,2))plusEq(x,p.count(step,false,ca,us,m));
        z y=sym(d,step),total=x;plusEq(total,y);
        cout<<d<<"211 "<<str(total)<<" "<<str(x)<<" "<<str(y)<<" "<<step<<endl;
    }
}

#include "e_rang.hpp"
using namespace Alt;
// A single nonzero row is a map W -> V* + F2. B uses the first b
// coordinate forms. S is zero, independent (P), or a graph functional (G).
struct Row{
    int d,e,r,b,k,D=0;
    char kind;
    u S,mask;
    w monmask;
    int m[10][10]{},i0[55]{},i1[55]{},cubic[10][10][10]{};
    vector<z> basis;
    Row(int d0,int e0,int r0,char tag):d(d0),e(e0),r(r0),b(r-(tag=='P')),k(e-r),kind(tag),
        S(tag=='P'?1u<<b:tag=='G'?1u:0u),mask((1u<<b)-1){
        assert(1<=r&&r<=6&&r<=e&&b<=d&&d<=10&&d+e<=12);
        auto put=[&](int i,int j){m[i][j]=m[j][i]=D;i0[D]=i;i1[D++]=j;};
        for(int i=0;i<d;i++)put(i,i);
        for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)put(i,j);
        assert(D*r<=144&&D*(k+1)<=144);monmask=(w(1)<<D)-1;
        int n=0;
        for(int i=0;i<d;i++)for(int j=i;j<d;j++)for(int l=j;l<d;l++){
            int t[]={i,j,l};
            do{cubic[t[0]][t[1]][t[2]]=n;}while(next_permutation(t,t+3));n++;
        }
        assert(n<=220);
        // beta(S(q)) + sum x_i q_i = 0, with squares as formal monomials.
        z eq[220]={};
        for(int a=0;a<r;a++)for(int h=0;h<D;h++){
            z y=z(1)<<(D*a+h);int i=i0[h],j=i1[h];
            if(S>>a&1){eq[cubic[i][i][j]]^=y;eq[cubic[i][j][j]]^=y;}
            if(a<b)eq[cubic[a][i][j]]^=y;
        }
        Big E;
        for(int i=0;i<n;i++)E.add(eq[i]);
        basis=E.kernel(D*r);assert(basis.size()<=88);
        for(z v:basis)for(int j=0;j<n;j++)assert(!parity(v&eq[j]));
    }
    w part(z x,int j)const{return w(x>>(D*j))&monmask;}
    w multiply(u a,u h)const{
        w out=0;
        for(;a;a&=a-1)for(u y=h;y;y&=y-1)out^=w(1)<<m[bit0(a)][bit0(y)];
        return out;
    }
    z order()const{
        z size=product(gl(b),blockOrder(d,b));
        return kind=='G'?exact(size,(1u<<b)-1):size;
    }
    struct Motion{z g,a,size;};
    vector<Motion> motions()const{
        vector<Representative> small;
        if(kind=='G'){
            // Fix e_1 in the b-dimensional quotient, not its dual.
            small=lower(b,1,1);
            for(auto& x:small)x.mat=transpose(x.mat,b);
        }else for(auto& x:glclasses[b])small.push_back({x.mat,x.size});
        z all=0;
        vector<Motion> list;
        for(auto [h,u0]:small){
            z a0=transpose(inv(h,b),b);
            z a=0;
            for(int j=0;j<b;j++)a|=z(col(a0,b,j))<<(r*j);
            if(r>b)a|=z(1)<<(r*b+b);
            assert(inv(a,r)&&act(transpose(a,r),r,S)==S);
            for(auto [g,v]:lower(d,b,h)){
                z wt=product(u0,v);
                for(int i=0;i<d;i++)for(int j=0;j<r;j++)
                    assert(parity(col(g,d,i)&col(a,r,j)&mask)==(i==j&&i<b));
                list.push_back({g,a,wt});plusEq(all,wt);
            }
        }
        assert(all==order());return list;
    }
    struct Pull{
        z g,a;
        u v[10]{};
        w t[55]{};
        Pull(const Row& R,Motion h):g(h.g),a(h.a){
            int d=R.d;z gt=transpose(g,d);
            for(int i=0;i<d;i++)v[i]=col(g,d,i);
            for(int j=0;j<R.D;j++)t[j]=R.multiply(col(gt,d,R.i0[j]),col(gt,d,R.i1[j]));
        }
    };
    vector<z> fixed(const Pull& P)const{
        z pivot[144]={},source[144];
        vector<z> out;
        for(z x:basis){
            z y=0;
            for(int i=0;i<r;i++){
                w q=part(x,i);
                y^=z(applyCols(P.t,q))<<(D*i);
                for(u v=col(P.a,r,i);v;v&=v-1)y^=z(q)<<(D*bit0(v));
            }
            while(y){
                int j=bit0(y);
                if(!pivot[j]){pivot[j]=y;source[j]=x;break;}
                y^=pivot[j];x^=source[j];
            }
            if(!y)out.push_back(x);
        }
        return out;
    }
    // Compute the central error of lifting a change of generators. The
    // normal form puts the V letters first, then W and the final bit.
    w shift(z q,const Pull& P)const{
        if(P.g==eye(d))return 0;
        u rel[55]={};
        for(int i=0;i<r;i++)for(w x=part(q,i);x;x&=x-1)rel[bit0(x)]|=1u<<i;
        auto collect=[&](u x,u y){
            u mid=0,tag=0;
            for(;y;y&=y-1){
                int i=bit0(y);
                tag^=mid&mask&(1u<<i);
                for(int j=d-1;j>=i;j--)if(x>>j&1){
                    u add=rel[m[i][j]];
                    tag^=add&x&mask&(~1u<<j);
                    tag^=add&mid&S;mid^=add;
                }
                x^=1u<<i;
            }
            return pair(mid,tag);
        };
        w out=0;
        for(int j=0;j<D;j++){
            int i=i0[j],l=i1[j];
            auto [mid,tag]=collect(P.v[l],P.v[i]);
            if(i!=l){
                auto [other,tg]=collect(P.v[i],P.v[l]);
                mid^=other;tag^=tg^(mid&other&S);
            }
            u rhs=0;
            for(u bits=rel[j];bits;bits&=bits-1){
                u val=col(P.a,r,bit0(bits));
                tag^=rhs&val&S;rhs^=val;
            }
            assert(rhs==mid);
            out|=w(parity(tag))<<j;
        }
        return out;
    }
    struct Trace{
        const Row& R;
        const Pull& P;
        Family& F;
        Big N;
        int r,D;
        w delta[96]{};
        bool moved=false;
        Trace(const Row& row,const Pull& p,Family& f,bool test):R(row),P(p),F(f),r(R.r),D(R.D){
            for(int i=0;i<D;i++)N.add(P.t[i]^(w(1)<<i));
            for(int j=0;j<r;j++)for(int i=0;i<R.d;i++){
                w x=w(R.S>>j&1)<<i;
                if(j<R.b)x^=w(1)<<R.m[i][j];
                N.add(x);
            }
            for(int i=0;i<F.n;i++){
                delta[i]=N.reduce(R.shift(F.mats[i],P));moved|=delta[i]!=0;
                if(test&&(F.n<=13||P.g!=eye(R.d)))for(int j=0;j<i;j++)
                    assert(N.reduce(R.shift(F.mats[i]^F.mats[j],P))==(delta[i]^delta[j]));
            }
        }
        z omega(int k,bool test)const{
            if(k<0)return 0;
            z total=0;
            for(auto h:extra[k]){
                Quotient M;M.b=N;
                for(int j=0;j<k;j++)for(int i=0;i<D;i++){
                    z x=z(P.t[i])<<(D*(j+1));
                    for(u m=(col(h.K,k,j)<<1)|((h.pi>>j)&1);m;m&=m-1)x^=z(1)<<(D*bit0(m)+i);
                    M.b.add(x);
                }
                M.finish(D*(k+1));
                Pencil W(F,(k+1)*r,M.f);
                for(int i=0;i<F.n;i++){
                    for(int j=0;j<r;j++){
                        z x=R.part(F.mats[i],j);
                        for(int b=0;b<=k;b++)W.ts[b*r+j][i]=M(x<<(D*b));
                    }
                    W.ts[(k+1)*r][i]=M(delta[i]);
                }
                plusEq(total,product(h.size,W.sum(test)));
            }
            return exact(total,gl(k)<<k);
        }
    };
    z go(int stride,bool test)const{
        double start=omp_get_wtime();
        Family full(r,D,basis);full.setup();z count=full.count();
        assert(bool(count)==full.nonempty());
        if(!count){
            cout<<kind<<" "<<r<<" "<<b<<" "<<basis.size()<<" 0 0 0 0 0 0 0 0"<<endl;
            return 0;
        }
        auto list=motions();
        int len=int(list.size());
        z total=0;w used=0,changed=0;
    
        {
            z partSum=0;
        
            for(int i=0;i<len;i+=stride){
                auto h=list[i];Pull P(*this,h);
                auto sol=fixed(P);Family F(r,D,sol);
                if(!F.nonempty())continue;
                used++;
                Trace T(*this,P,F,test);
                changed+=T.moved;
                z hi=T.omega(k,test),lo=T.omega(k-1,test);
                assert(hi>=lo);plusEq(partSum,product(hi-lo,h.size));
            }
        
            plusEq(total,partSum);
        }
        z result=0;
        if(stride==1){
            if(total%order()||!total){
                cerr<<"Division "<<d<<" "<<e<<" "<<r<<" "<<kind<<" "<<str(total)<<" / "<<str(order())<<endl;
                abort();
            }
            result=exact(total,order());
        }
        cout<<kind<<" "<<r<<" "<<b<<" "<<basis.size()<<" "<<str(count)<<" "<<len<<" "<<used<<" "<<changed<<" "<<str(total)<<" "<<str(order())<<" "<<str(result)<<" "<<omp_get_wtime()-start<<endl;
        return result;
    }
};
#ifndef EINS_LIBRARY
int main(int argc,char**argv){
    assert(argc>=4);double st=omp_get_wtime();
    int d=stoi(argv[1]),e=stoi(argv[2]),step=stoi(argv[3]);bool test=argc>4;
    assert(d>=1&&d<=10&&e>=1&&e<=8&&d+e<=12&&e<=d*(d+1)/2&&step>0);
    prepare();
    z sum=0;
    for(int r=1;r<=min(e,d+1);r++)for(char tag:{'B','G','P'}){
        if(r>d&&tag!='P')continue;
        Row row(d,e,r,tag);
        plusEq(sum,row.go(step,test));
    }
    if(step==1){
        cerr<<"Summe "<<d<<" "<<e<<" "<<str(sum)<<" ";
    }else cerr<<"Probe "<<d<<" "<<e<<" "<<step<<" ";
    cerr<<omp_get_wtime()-st<<endl;
}
#endif

#pragma once
#include "k3_basis.hpp"
#include "k3_eltern.hpp"
struct Data:Central{
    int t,f;
    u64 ker[32]{};u32 proj[28]{},sel[28]{},lift[32][32]{};
    BasisK<u64> K; BasisK<u32> E;
    Data(const Parent& p):Central(p),t(p.t),f(D-e){
        auto rows=lower();assert(int(rows.size())==t);
        for(int i=0;i<t;i++){K.add(rows[i],b1(i));ker[i]=rows[i];}
        for(int i=0;i<e;i++)E.add(p.q[i],b1(i));
        int l=0;
        for(int i=0;i<D;i++)if(!E.p[i]){sel[l]=i;E.add(b1(i),b1(e+l++));}
        assert(f==l);
        for(int i=0;i<D;i++)proj[i]=E.coords(b1(i))>>e;
        for(int r=0;r<t;r++)for(int j=0;j<e;j++){
            u32 u=ker[r]>>(m*j);
            for(int i=0;i<d;i++){
                u32 y=(u&b1(d))?proj[i]:0;
                EACH(a,u&(b1(d)-1))y^=proj[index[lo(a)][i]];
                lift[r][j*d+i]=y;
            }
        }
        // Der Kollektor trägt nun gleichzeitig alle Basiszeilen von T.
        for(int j=0;j<e;j++)for(int i=0;i<=d;i++){
            u32 z=0;for(int a=0;a<t;a++)if(ker[a]&b2(m*j+i))z|=b1(a);
            rel[d+j][i==d?d+j:i].form=z;
        }
    }
};
vector<ClassK> classes[5];
struct Action{
    const Data& p;
    int h,d,e,t,f;
    u32 A[32]{},T[32]{},C[32]{};
    Action(const Data& in,int h0,const vector<int>& g):p(in),h(h0),d(p.d),e(p.e),t(p.t),f(p.f){
        assert(f*h<128);
        u32 pull[8]{},Q[28]{},H[8]{};
        for(int i=0;i<d;i++)for(int j=0;j<d;j++)if(g[j]&b1(i))pull[i]|=b1(j);
        for(int j=0;j<p.D;j++)EACH(a,pull[p.u[j]])EACH(b,pull[p.v[j]])Q[j]^=b1(p.index[lo(a)][lo(b)]);
        for(int i=0;i<f;i++)A[i]=p.E.coords(Q[p.sel[i]])>>e;
        for(int i=0;i<e;i++){
            u32 y=0;
            for(int j=0;j<p.D;j++)if(p.rel[p.v[j]][p.u[j]].word&b1(d+i))y^=Q[j];
            u32 c=p.E.coords(y);assert(c<b1(e));
            EACH(a,c)H[lo(a)]|=b1(i);
        }
        SpanK<u32> check;
        for(int r=0;r<t;r++){
            u64 out=0;
            for(int i=0;i<e;i++){
                u32 x=0;EACH(a,H[i])x^=p.ker[r]>>(p.m*lo(a));
                out|=u64(app(pull,x&(b1(d)-1))|(x&b1(d)))<<(i*p.m);
            }
            check.add(T[r]=p.K.coords(out));
        }
        assert(check.r==t);
        for(int j=0;j<p.D;j++){
            int b=p.v[j],a=p.u[j];
            Central::Elem l{u32(g[b]),0},r{};
            p.add(l,{u32(g[a]),0});
            if(a!=b){r.word=g[a];p.add(r,{u32(g[b]),0});}
            EACH(k,p.rel[b][a].word>>d)p.add(r,{H[lo(k)]<<d,0});
            assert(l.word==r.word);
            EACH(i,l.form^r.form)C[lo(i)]^=p.proj[j];
        }
    }
    template<class W> U direct(){
        assert(h*f<int(sizeof(W)*8));U z=0;
        vector<u32> a(b1(t)),c(b1(t));vector<array<u32,32>> j(b1(t));
        for(u32 i=1;i<b1(t);i++){
            int l=lo(i);u32 v=i&(i-1);a[i]=a[v]^T[l];c[i]=c[v]^C[l];
            for(int m=0;m<d*e;m++)j[i][m]=j[v][m]^p.lift[l][m];
        }
        u64 seen=0;
        spaces(t,h,[&](const u32* row){
            seen++;
            W mat[8]{},rhs=0;
            for(int i=0;i<h;i++){
                u32 x=a[row[i]];
                for(int l=0;l<h;l++)if(x&(row[l]&-row[l])){x^=row[l];mat[l]|=W(1)<<(i*f);}
                if(x)return;
                rhs|=W(c[row[i]])<<(i*f);
            }
            SpanK<W> span;
            for(int i=0;i<h;i++)for(int l=0;l<f;l++)span.add((W(A[l])<<(i*f))^(mat[i]<<l));
            for(int l=0;l<d*e&&span.r<f*h;l++){
                W x=0;
                for(int i=0;i<h;i++)x|=W(j[a[row[i]]][l])<<(i*f);
                span.add(x);
            }
            if(!span.add(rhs))inc(z,b3(h*f-span.r));
        });
        assert(seen==gaussian(t,h));return z;
    }
    // Y:F -> L, RY=YA. Bei R=1 genügen Zeilenräume von Y.
    template<class F> void functionals(const MatrixK& R,F visit){
        if(R==unitK(h)){
            SpanK<u32> s;
            for(int i=0;i<f;i++)s.add(A[i]^b1(i));
            auto v=s.kernel(f);
            u64 mult=1;
            for(int r=0;r<=min(h,int(v.size()));r++){
                spaces(v.size(),r,[&](auto rows){
                    u32 y[8]={};
                    for(int i=0;i<r;i++)y[i]=app(v.data(),rows[i]);
                    visit(y,mult);
                });
                mult*=b2(h)-b2(r);
            }
        }else{
            SpanK<u32> s;
            for(int j=0;j<f;j++)for(int i=0;i<h;i++){
                u32 x=A[j]<<(i*f);
                for(int l=0;l<h;l++)if(R[l]&b1(i))x^=b1(l*f+j);
                s.add(x);
            }
            auto v=s.kernel(h*f);
            for(u32 z=0;z<b1(v.size());z++){
                u32 y[8]={},x=app(v.data(),z);
                for(int i=0;i<h;i++)y[i]=(x>>(i*f))&(b1(f)-1);
                visit(y,1);
            }
        }
    }
    U dual(){
        assert(t*h<64&&f*h<32&&h<=4);
        U total=0;
        for(auto& [weight,R]:classes[h]){
            SpanK<u64> base;
            for(int j=0;j<h;j++)for(int i=0;i<t;i++){
                u64 x=0;
                for(int l=0;l<t;l++)if(T[l]&b1(i))x^=b2(l+j*t);
                EACH(k,R[j])x^=b2(i+t*lo(k));
                base.add(x);
            }
            vector<pair<int,vector<u64>>> mob;
            for(int r=0;r<=h;r++)spaces(h,r,[&](const u32* row){
                int coef=(r%2?-1:1)*int(b1(r*(r-1)/2));
                vector<u64> v;
                for(int j=0;j<r;j++){
                    u64 x=0;EACH(a,row[j])x|=b2(t*lo(a));
                    for(int i=0;i<t;i++)v.push_back(x<<i);
                }
                mob.emplace_back(coef,move(v));
            });
            U plus=0,minus=0;
            functionals(R,[&](const u32* y,u64 mult){
                auto s=base;
                u64 rhs=0;
                for(int j=0;j<h;j++)for(int l=0;l<t;l++)
                    if(__builtin_parity(C[l]&y[j]))rhs^=b2(l+j*t);
                // J M R = J T M, also trace(R Y J M).
                u32 v[8]{};
                for(int i=0;i<h;i++)EACH(a,R[i])v[lo(a)]^=y[i];
                for(int a=0;a<d*e;a++){
                    u64 x=0;
                    for(int j=0;j<h;j++)if(v[j])for(int i=0;i<t;i++)
                        if(__builtin_parity(v[j]&p.lift[i][a]))x^=b2(i+j*t);
                    s.add(x);
                }
                for(auto& [coef,rows]:mob){
                    auto w=s;for(auto u:rows)w.add(u);
                    if(!w.add(rhs))inc(coef<0?minus:plus,b3(h*t-w.r),mult*abs(coef));
                }
            });
            assert(plus>=minus);inc(total,plus-minus,weight);
        }
        assert(total%gl(h)==0);return total/gl(h);
    }
    U sockel();
    U solve(){
        bool small=h<=4&&t*h<64&&h*f<=15;
        if(t>=8 && gaussian(t,h)>30000 && !(small&&t>=9))return sockel();
        if(small&&t>=9)return dual();
        U z=h*f<64?direct<u64>():direct<U>();
#ifdef TEST
        if(small)assert(z==dual());
#endif
        return z;
    }
};

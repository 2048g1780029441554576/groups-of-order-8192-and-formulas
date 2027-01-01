#pragma once
inline U big(int i){return U(1)<<i;}
inline u64 two(int i){return one(i);}
template<class T>int low(T x){return loBit(x);}
inline int high(u64 x){return 63-__builtin_clzll(x);}
#define LOOP(k,v) BITS(k,v)
#include "polynom.hpp"
#ifdef SYMBOL
#include "bool.hpp"
#endif
struct Diag{const Act* a;Matrix V;u64 w;};
// Alle Wörter in d+e+h+k+l Koordinaten. Je Koordinate 128 parallele Belegungen.
struct Word5{U x[14]{};U& operator[](int i){return x[i];}U operator[](int i)const{return x[i];}};
struct Rel5{int j,i;};
struct Loc5{int j,i,s;}; // i=-1 für Bilder
#ifdef SAMPLE
double cpu();
double extrap=0;
#endif
struct K5{
    int d,e,h,k,l,b,c,f,n; // erste Indizes von Z,U,Y sind b,c,f
    int wt[14],start[7];
    Word5 rel[14][14],im[14];
    vector<Rel5> rels[6];
    struct Triple{int j,i,t;};
    vector<Triple> checks[6];
    vector<Loc5> params[4];
    int shifts[4]{};
    u32 q[7][7]{};
    K5(const K4System& a):d(a.d),e(a.e),h(a.h),k(a.k),l(1),b(d+e),c(b+h),f(c+k),n(f+1){
        start[1]=0;start[2]=d;start[3]=b;start[4]=c;start[5]=f;start[6]=n;
        for(int i=1;i<=5;i++)fill(wt+start[i],wt+start[i+1],i);
        for(int j=0;j<f;j++)for(int i=0;i<=j;i++){
            int t=i==j?wt[j]+1:wt[i]+wt[j];
            if(t>5)continue;
            rels[t].push_back({j,i});
            u32 v=0;
            if(t==2)v=q[i][j]=q[j][i]=a.q_col[mon[i][j]];
            if(t==3)v=i==j?a.S[j-d]:a.B[i][j-d];
            if(t==4)for(int r=0;r<k;r++){
                u32 u=i==j?a.T[r]>> (j-b):j>=b?a.C[r][i]>>(j-b):a.F[r][j-d]>>(i-d);
                v|=(u&1)<<r;
            }
            BITS(s,v)rel[j][i][start[t]+low(s)]=~U(0);
        }
        for(int j=0;j<f;j++)for(int i=0;i<=j;i++)for(int t=0;t<=i;t++){
            int r=j==i?wt[j]+1+wt[t]:i==t?wt[j]+wt[i]+1:wt[j]+wt[i]+wt[t];
            if(r<=5)checks[r].push_back({j,i,t});
        }
    }
    void add(Word5& x,int i,U a)const{
        if(i>=f){x[i]^=a;return;}
        if(i>=c){
            U z=x[i]&a;x[i]^=a;
            for(int r=f;r<n;r++)x[r]^=rel[i][i][r]&z;
            return;
        }
        if(i>=b){
            U z=x[i]&a;x[i]^=a;
            if(z)for(int r=c;r<n;r++)if(U y=z&rel[i][i][r])add(x,r,y);
            return;
        }
        int end=i>=d?c:f;
        U tail[14];
        for(int j=i+1;j<end;j++){tail[j]=x[j]&a;x[j]^=tail[j];}
        U both=x[i]&a;x[i]^=a;
        if(both)mul(x,rel[i][i],both,start[wt[i]+1]);
        for(int j=i+1;j<end;j++)if(U z=tail[j]){
            add(x,j,z);
            if(wt[j]+wt[i]<=5)mul(x,rel[j][i],z,start[wt[j]+wt[i]]);
        }
    }
    void mul(Word5& x,const Word5& y,U mask=~U(0),int from=0)const{
        for(int i=from;i<n;i++)if(U a=y[i]&mask)add(x,i,a);
    }
    Word5 pair5(int j,int i)const{
        Word5 a=rel[j][i];if(i!=j)a[j]=a[i]=~U(0);return a;
    }
    template<class F> void triple(int t,F fun)const{
        for(auto [j,i,r]:checks[t]){
            auto a=pair5(j,i);add(a,r,~U(0));
            Word5 v;v[j]=~U(0);mul(v,pair5(i,r));
            fun(a,v);
        }
    }
    template<class F> void errors(int t,F fun)const{
        for(auto [j,i]:rels[t]){
            Word5 a=im[j],v{};
            mul(a,im[i],~U(0),start[wt[i]]);
            if(i!=j){v=im[i];mul(v,im[j],~U(0),start[wt[j]]);}
            for(int s=start[t];s<n;s++)if(U z=rel[j][i][s])mul(v,im[s],z,start[wt[s]]);
            fun(a,v);
        }
    }
    // Führende Kopplungen auf der letzten Schicht.
    vector<u32> kernel(){
        int m=rels[5].size();assert(m<32);
        for(int i=0;i<m;i++){auto [j,t]=rels[5][i];rel[j][t][f]=big(i);}
        Affine eq;
        triple(5,[&](auto& a,auto& v){eq.put(a[f]^v[f]);});
        assert(!eq.bad);
        U forms[128];int dim=eq.expand(forms,m);
        vector<u32> rows(dim,0);
        for(int i=0;i<m;i++)BITS(z,forms[i]>>1)rows[low(z)]|=unit(i);
        // Bestimmtheit durch U-Quadrate und [U,V].
        Piv<u32> test;u32 mask=0;
        for(int i=0;i<m;i++)if(rels[5][i].j>=c)mask|=unit(i);
        for(u32 a:rows)test.add(a&mask);
        assert(test.rank==dim);
        return rows;
    }
    void setl(int last){
        l=last;n=f+l;assert(n<=13);
        start[6]=n;fill(wt+f,wt+n,5);
        for(int t=1;t<=3;t++){
            auto& v=params[t];
            for(int j=0;j<start[6-t];j++)for(int r=start[wt[j]+t];r<start[wt[j]+t+1];r++)
                v.push_back({j,-1,r});
            shifts[t]=v.size();
            for(int w=2;w<=5-t;w++)for(auto [j,i]:rels[w])
                for(int r=start[w+t];r<start[w+t+1];r++)v.push_back({j,i,r});
            assert(v.size()<127);
        }
#ifdef WECHSEL
        reverse(params[2].begin(),params[2].end());
#endif
    }
    U& at(Loc5 p){return (p.i<0?im[p.j]:rel[p.j][p.i])[p.s];}
    void diag(const Diag& g){
        const Matrix *m[6]={nullptr,&g.a->G,&g.a->H,&g.a->R,&g.a->Q4,&g.V};
        for(int r=1;r<=5;r++)for(int i=start[r];i<start[r+1];i++){
            im[i]={};BITS(u,m[r]->col[i-start[r]])im[i][start[r]+low(u)]=~U(0);
        }
    }
    void unitset(int t){int i=0;for(auto p:params[t])at(p)=big(i++);}
    void clearset(int t){for(auto p:params[t])at(p)=0;}
    template<class F>void consistency(int t,F fun)const{
        for(int w=3;w<=5-t;w++)triple(w,[&](auto& a,auto& v){
            for(int i=start[w+t];i<start[w+t+1];i++)fun(a[i]^v[i]);
        });
    }
    template<class F>void image(int t,F fun)const{
        for(int w=2;w<=5-t;w++)errors(w,[&](auto& a,auto& v){
            for(int i=start[w+t];i<start[w+t+1];i++)fun(a[i]^v[i]);
        });
    }
    // Wahl eines Transversals für die Scherungen in p. Innere Automorphismen
    // der V-Erzeuger liefern in jedem Fall einen Teil des Stabilisators.
    int first(Affine& eq,const Diag& id){
        diag(id);unitset(1);clearset(2);clearset(3);
        consistency(1,[&](U x){eq.eval(x);});
        if(eq.bad)return 0;
        Piv<U> pivot;
        int idx=shifts[1];
        U rows[128];
        image(1,[&](U x){
            assert(!(x>>shifts[1]));
            rows[idx++]=x;
        });
        assert(idx==int(params[1].size()));
        for(int i=shifts[1];i<idx;i++){
#ifdef WECHSEL
            int j=idx+shifts[1]-1-i;
#else
            int j=i;
#endif
            int rank=pivot.rank;pivot.add(rows[j]);
            if(rank!=pivot.rank)eq.put(big(j));
        }
        return shifts[1]-pivot.rank;
    }
    int inner(Affine& eq,const Diag& g)const{
        Piv<u32> p;
        for(int j=0;j<d;j++)for(int t=0;t<e;t++){
            u32 x=0;
            BITS(a,g.a->G.col[j])for(int i=0;i<d;i++)if(i!=low(a)&&((q[i][low(a)]>>t)&1))x^=unit(i);
            int r=p.rank;p.add(x);if(p.rank!=r)eq.put(big(j*e+t));
        }
        return p.rank;
    }
    #include "k5_solve.hpp"
    void run(int last,const vector<Act>& stab,const vector<u64>& weights,bool full,Stats& st){
        auto rows=kernel();int t=rows.size();
        if(t<last)return;
        setl(last);U total=0;
        subspaces(t,l,0,gaussian(t,l),1,[&](const u32* row){
            u32 a[4]{};
            Piv<u32> sub;
            for(int i=0;i<l;i++){a[i]=app(rows.data(),row[i]);sub.add(a[i],unit(i));}
            for(size_t m=0;m<rels[5].size();m++){
                auto [j,i]=rels[5][m];for(int s=0;s<l;s++)rel[j][i][f+s]=-U((a[s]>>m)&1);
            }
            // Am letzten Schritt alle Rahmen, auch für vollständige Gruppen.
            vector<Diag> dd;
            int id=-1;
            for(size_t i=0;i<stab.size();i++){
                if(!weights[i])continue;
                auto& g=stab[i];
                auto move=[&](int j){
                    if(j<d)return g.G.col[j];
                    if(j<b)return g.H.col[j-d]<<d;
                    if(j<c)return g.R.col[j-b]<<b;
                    return g.Q4.col[j-c]<<c;
                };
                Matrix V{};bool stable=true;
                for(int s=0;s<l;s++){
                    u32 x=0;
                    for(size_t m=0;m<rels[5].size();m++){
                        auto [j,r]=rels[5][m];u32 z=move(j),y=move(r);int p=0;
                        BITS(w,a[s]){
                            auto [jj,rr]=rels[5][low(w)];
                            if((z&unit(jj))&&(y&unit(rr))&&(j==r)==(jj==rr))p^=1;
                        }
                        if(p)x|=unit(m);
                    }
                    u32 v=sub.project(x);if(x){stable=false;break;}
                    BITS(w,v)V.col[low(w)]|=unit(s);
                }
                if(!stable)continue;
                if(g.is_id)id=dd.size();
                dd.push_back({&g,V,weights[i]});
            }
            assert(id>=0);
            Affine eq;int r=first(eq,dd[id]);if(eq.bad)return;
            st.admit++;
#ifdef BRUECKE
            for(auto& g:dd){st.fix++;increment(total,simultan(*this,g),g.w);}
#else
            for(auto& g:dd){st.fix++;increment(total,detail(g,eq,r,st),g.w);}
#endif
        });
#ifdef SAMPLE
        return;
#endif
        if(full){
            u64 o=stab.size();assert(st.order%o==0&&total%o==0);
            assert(!__builtin_mul_overflow(total/o,U(st.order),&total));
        }
        increment(st.sum,total);
    }
};

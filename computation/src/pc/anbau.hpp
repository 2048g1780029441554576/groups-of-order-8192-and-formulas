    struct Sym{
        int n,c,d;
        const int *wt,*start;
        BWord rel[14][14],im[14];
        const vector<PairH>* R;
        const vector<Loc>* triples;
        vector<BP*> active;
        Sym(const PC& a,const Map& g):n(a.n),c(a.c),d(a.d),wt(a.wt),start(a.start),R(a.R),triples(a.triples){
            for(int j=0;j<n;j++){
                BITS(i,v32(g[j]))im[j][low(i)]=BP(0);
                for(int i=0;i<=j;i++)for(int s=0;s<n;s++)if(a.rel[j][i][s])rel[j][i][s]=BP(0);
            }
        }
    void add(BWord& l,int i,BP a,int end)const{
        const int u=wt[i];
        if(u==end){l[i]^=a;return;}
        int top=start[end-u+1];
        BP suffix[14];
        BP both;
        if(a.m.size()==1&&!a.m[0]){
            for(int j=i+1;j<top;j++){suffix[j]=l[j];l[j]={};}
            both=l[i];
        }else{
            for(int j=i+1;j<top;j++)if(l[j]){suffix[j]=l[j]&a;l[j]^=suffix[j];}
            both=l[i]&a;
        }
        l[i]^=a;
        if(both)mul(l,rel[i][i],both,start[u+1],end);
        for(int j=i+1;j<top;j++)if(BP x=suffix[j]){
            add(l,j,x,end);mul(l,rel[j][i],x,start[u+wt[j]],end);
        }
    }
    void mul(BWord& l,const BWord& r,BP a,int from,int end)const{
        for(int i=from;i<start[end+1];i++)if(r[i])if(BP x=r[i]&a)add(l,i,x,end);
    }
    BWord pairword(int j,int i)const{
        BWord a=rel[j][i];if(i!=j)a[j]=a[i]=BP(0);return a;
    }
    template<class F> void triple(int w,int end,F fun)const{
        for(auto [j,i,s]:triples[w]){
            auto a=pairword(j,i);add(a,s,BP(0),end);
            BWord b;b[j]=BP(0);mul(b,pairword(i,s),BP(0),0,end);
            for(int r=start[end];r<start[end+1];r++)fun(a[r]^b[r]);
        }
    }
    template<class F> void errors(int t,F fun)const{
        for(int w=2;w<=c-t;w++)for(auto [j,i]:R[w]){
            int end=t+w;
            BWord a=im[j],b;
            mul(a,im[i],BP(0),start[wt[i]],end);
            if(i!=j){b=im[i];mul(b,im[j],BP(0),start[wt[j]],end);}
            for(int r=start[w];r<start[end+1];r++)if(BP x=rel[j][i][r])mul(b,im[r],x,start[wt[r]],end);
            for(int r=start[end];r<start[end+1];r++)fun(a[r]^b[r],r);
        }
    }
        vector<BP> eq;
        u64 vars=0;
        bool reduce(){
            for(;;){
                unordered_map<u64,int> basis;
                u64 bit=0;BP rhs;int n0=0;
                for(auto& row:eq){
                    while(row){
                        int degree=0;u64 m=0;
                        for(u64 x:row.m)if(__builtin_popcountll(x)>=degree){
                            m=x;degree=__builtin_popcountll(x);
                        }
                        if(!degree)return false;
                        if(degree==1){bit=m;rhs=row^BP(m);break;}
                        auto [it,ok]=basis.emplace(m,n0);
                        if(ok){if(&eq[n0]!=&row)eq[n0]=move(row);n0++;break;}
                        row^=eq[it->second];
                    }
                    if(bit)break;
                }
                if(!bit){eq.resize(n0);return true;}
                assert(vars&bit);vars^=bit;
                for(auto& x:eq)x.sub(bit,rhs);
                for(auto p:active)p->sub(bit,rhs);
            }
        }
    };
#include "zeuge.hpp"
    U anbau(const Map& g){
#if defined(BRUECKE) || defined(KETTEN)
        pool.reset();
#endif
        Sym z(*this,g);int den=0;
        for(int t=1;t<=c-2;t++){
            int M=X[t].size(),a=shift[t].size(),N=M+a;
            assert(N<127&&a<64);
            stats.nodes[t]++;
            u64 test=0;if(!witness(z.eq,test))return 0;for(auto& q:z.eq)assert(!eval(q,test));
            auto zero=[test](const BP& x){return eval(x,test)?~U(0):U(0);};
            for(int u=1;u<t;u++)for(auto p:X[u])at(p)=zero(z.rel[p.j][p.i][p.s]);
            vector<U> fixed;
            images(id);
            for(int i=0;i<a;i++){auto [j,s]=shift[t][i];im[j][s]|=big(i);}
            int u=0;
            Piv<U> pivot;
            errors(t,[&](U x,int){
                assert(!(x>>a));
                int r=pivot.rank;pivot.add(x);
                if(pivot.rank>r)fixed.push_back(big(u));
                u++;
            });
            assert(u==M);
            Piv<u32> inner;
            for(int i=0;i<a;i++){
                auto [j,s]=shift[t][i];u32 v=0;
                BITS(y,u32(g[j]))for(int l=start[t];l<start[t+1];l++){
                    int k=low(y);
                    if(k!=l&&rel[max(k,l)][min(k,l)][s])v^=unit(l);
                }
                int r=inner.rank;inner.add(v);
                if(inner.rank>r)fixed.push_back(big(M+i));
            }
            den+=a-int(fixed.size());
            images(g);
            for(int u=1;u<t;u++)for(auto p:shift[u])im[p.j][p.i]=zero(z.im[p.j][p.i]);
            for(int i=0;i<M;i++)at(X[t][i])=big(i);
            for(int i=0;i<a;i++){auto [j,s]=shift[t][i];im[j][s]|=big(M+i);}
            vector<U> lhs;
            vector<unsigned char> rhs;
            auto column=[&](U x){lhs.push_back(x^-U(x>>127));if(!z.vars)rhs.push_back(x>>127);};
            // The first consistency equations were reduced once per frame.
#ifndef BRUECKE
            if(t==1){
                assert(!z.vars);
                for(auto row:initial.row)if(row){
                    lhs.push_back(row&~Aff::C);rhs.push_back(row>>127);
                }
            }else
#endif
            for(int w=3;w<=c-t;w++)triple(w,w+t,column);
            errors(t,[&](U x,int){column(x);});
            for(int u=1;u<=t;u++)clear(u);
            U left[128]{};BP right[128];int rank=0;
            for(int i=0;i<N;i++)z.active.push_back(&right[i]);
            auto add=[&](U x,BP value){
                while(x){
                    int j=low(x);assert(j<N);
                    if(!left[j]){left[j]=x;right[j]=move(value);rank++;return;}
                    x^=left[j];value^=right[j];
                }
                if(value)z.eq.push_back(move(value));
            };
            for(U x:fixed)add(x,{});
            size_t idx=0;
            if(!z.vars){
                for(auto b:rhs)add(lhs[idx++],b?BP(0):BP());
            }else{
            for(int w=3;w<=c-t;w++)z.triple(w,w+t,[&](BP x){add(lhs[idx++],move(x));});
            z.errors(t,[&](BP x,int){add(lhs[idx++],move(x));});
            }
            assert(idx==lhs.size());
            // The final solver eliminates its own linear rows.
            if(t<c-2&&!z.reduce())return 0;
            z.active.resize(z.active.size()-N);
            stats.mx[t]=max(stats.mx[t],N-rank);
            if(t==c-2){
                int free=N-rank;
                U x=Algebra::solve(move(z.eq),z.vars);
                if(free>=den){assert(free-den<128&&x<=(~U(0)>>(free-den)));return x<<(free-den);}
                assert(den-free<128&&!(x&(big(den-free)-1)));return x>>(den-free);
            }
            BP* vars[128];
            for(int i=0;i<M;i++){auto p=X[t][i];vars[i]=&z.rel[p.j][p.i][p.s];}
            for(int i=0;i<a;i++){auto [j,s]=shift[t][i];vars[M+i]=&z.im[j][s];}
            for(int j=N-1;j>=0;j--){
                BP& q=*vars[j];
                if(!left[j]){
                    u64 b=(~z.vars)&(z.vars+1);assert(b&&b<one(63));
                    z.vars|=b;q=BP(b);
                }else{
                    q=move(right[j]);
                    BITS(v,left[j]^big(j))q^=*vars[low(v)];
                }
                if(q)z.active.push_back(vars[j]);
            }
        }
        abort();
    }

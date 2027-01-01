    // Gleichzeitig der konstante Anteil als Polynom und alle Richtungen am Zeugen.
    struct Zelle {
        BP p;
        U u=0;
        Zelle()=default;
        Zelle(BP b,U w):p(move(b)),u(w){}
        explicit operator bool()const{return u||bool(p);}
        Zelle& operator^=(const Zelle& y){u^=y.u;p^=y.p;return *this;}
        Zelle operator&(const Zelle& y)const{return {p&y.p,u&y.u};}
        U diff()const{return u^-U(u>>127);}
    };
    using Folge=array<Zelle,14>;
    struct Links {
        const PC& base;
        Folge r[14][14]{},im[14]{};
        Zelle eins{BP(0),~U(0)};
        explicit Links(const PC& a):base(a){}
        // x_j links vor ein normales Wort ab Index i0 setzen. Bei einer
        // Vertauschung zuerst den Kommutator in den Rest einfügen.
        void vor(Folge& y,int j,const Zelle& a,int i0,int end)const{
            if(!a)return;
            int w=base.wt[j];
            if(w<end){
                int hi=min(j,base.start[end-w+1]);
                for(int i=i0;i<hi;i++)if(y[i]){
                    auto mask=a&y[i];
                    if(mask)produkt(y,r[j][i],mask,i+1,end,base.start[w+base.wt[i]]);
                }
                if(y[j]){
                    auto mask=a&y[j];
                    if(mask)produkt(y,r[j][j],mask,j+1,end,base.start[w+1]);
                }
            }
            y[j]^=a;
        }
        void produkt(Folge& y,const Folge& x,const Zelle& a,int i0,int end,int from)const{
            for(int j=base.start[end+1]-1;j>=from;--j)if(x[j])
                vor(y,j,a&x[j],i0,end);
        }
        Folge paar(int j,int i)const{
            Folge f=r[j][i];if(j!=i)f[j]=f[i]=eins;return f;
        }
        template<class F> void gleich(Folge& a,const Folge& b,int end,F fn)const{
            for(int i=base.start[end];i<base.start[end+1];i++)fn(a[i]^=b[i]);
        }
        template<class F> void tripel(int t,F fn)const{
            for(int w=3;w<=base.c-t;w++)for(auto [j,i,k]:base.triples[w]){
                int e=w+t;
                Folge a{};a[k]=eins;
                produkt(a,paar(j,i),eins,0,e,0);
                Folge b=paar(i,k);vor(b,j,eins,0,e);
                gleich(a,b,e,fn);
            }
        }
        template<class F> void bilder(int t,F fn)const{
            auto& wt=base.wt;
            for(int w=2;w<=base.c-t;w++)for(auto [j,i]:base.R[w]){
                int e=w+t;
                Folge a=im[i],b{};
                produkt(a,im[j],eins,0,e,base.start[wt[j]]);
                for(int h=base.start[e+1]-1;h>=base.start[w];h--)if(r[j][i][h])
                    produkt(b,im[h],r[j][i][h],0,e,base.start[wt[h]]);
                if(j!=i){
                    produkt(b,im[j],eins,0,e,base.start[wt[j]]);
                    produkt(b,im[i],eins,0,e,base.start[wt[i]]);
                }
                gleich(a,b,e,fn);
            }
        }
    };
    U links(const Map& g){
        Sym z(*this,g);
        int den=0;
        for(int t=1;t<=c-2;t++){
            stats.nodes[t]++;
            u64 test=0;if(!witness(z.eq,test))return 0;
            int M=X[t].size(),a=shift[t].size(),N=M+a;
            assert(N<127&&a+dim[t]<127);
            Links b(*this);
            auto lade=[test](const BP& p){return Zelle(p,-U(eval(p,test)));};
            for(int j=0;j<n;j++){
                b.im[j][j].u=~U(0);
                for(int i=0;i<=j;i++)for(int s=0;s<n;s++)if(z.rel[j][i][s])
                    b.r[j][i][s].u=-U(eval(z.rel[j][i][s],test));
            }
            U sp[128]{};
            for(int h=0;h<a;h++){
                auto [j,s]=shift[t][h];
                b.im[j][s].u=big(h);
                // Wechsel der Präsentation führt auf simultane Konjugation.
                for(int l=0;l<a;l++){
                    auto [q,v]=shift[t][l];
                    if(j==q&&(g[v]&unit(s)))sp[M+h]^=big(l);
                    if(s==v&&(g[j]&unit(q)))sp[M+h]^=big(l);
                }
                // Noch die inneren Änderungen der Hebung im Ziel.
                for(int l=start[t];l<start[t+1];l++)
                    BITS(y,u32(g[j])){
                        int k=low(y);
                        if(k!=l&&rel[max(k,l)][min(k,l)][s])sp[M+h]^=big(a+l-start[t]);
                    }
            }
            int q=0;
            b.bilder(t,[&](Zelle& v){assert(!(v.u>>a));sp[q++]=v.u;});
            assert(q==M);
            // Zuerst Bildkoordinaten, erst danach Relationskoordinaten.
            Piv<U> pivot;
            vector<int> fixed;
            for(int i=N-1;i>=0;i--){
                int before=pivot.rank;pivot.add(sp[i]);
                if(pivot.rank>before)fixed.push_back(i);
            }
            den+=a-int(fixed.size());
            for(int j=0;j<n;j++)for(int s=0;s<n;s++)b.im[j][s]=lade(z.im[j][s]);
            for(int j=0;j<n;j++)for(int i=0;i<=j;i++)for(int s=0;s<n;s++)if(z.rel[j][i][s])
                b.r[j][i][s]=lade(z.rel[j][i][s]);
            BP* vars[128];
            for(int h=0;h<M;h++){auto [j,i,s]=X[t][h];vars[h]=&z.rel[j][i][s];b.r[j][i][s].u=big(h);}
            for(int h=0;h<a;h++){auto [j,s]=shift[t][h];vars[M+h]=&z.im[j][s];b.im[j][s].u=big(M+h);}
            U lhs[128]{};BP rhs[128];int rank=0;
            auto add=[&](U x,BP value){
                while(x){
                    int j=low(x);
                    if(!lhs[j]){lhs[j]=x;rhs[j]=move(value);rank++;return;}
                    x^=lhs[j];value^=rhs[j];
                }
                if(value)z.eq.push_back(move(value));
            };
            for(int i:fixed)add(big(i),{});
            auto submit=[&](Zelle& v){
                assert((v.u>>127)==eval(v.p,test));
                add(v.diff(),move(v.p));
            };
            b.bilder(t,submit);b.tripel(t,submit);
            for(int i=0;i<N;i++)z.active.push_back(&rhs[i]);
            if(!z.reduce())return 0;
            z.active.resize(z.active.size()-N);
            stats.mx[t]=max(stats.mx[t],N-rank);
            if(t==c-2){
                int ex=N-rank-den;
                U ans=Algebra::solve(move(z.eq),z.vars);
                if(ex>=0){assert(ex<128&&ans<=(~U(0)>>ex));return ans<<ex;}
                assert(ex> -128&&!(ans&(big(-ex)-1)));return ans>>(-ex);
            }
            for(int j=N-1;j>=0;j--){
                auto& out=*vars[j];
                if(!lhs[j]){
                    u64 fresh=~z.vars&(z.vars+1);assert(fresh&&fresh<one(63));
                    z.vars|=fresh;out=BP(fresh);
                }else{
                    out=move(rhs[j]);
                    BITS(y,lhs[j]^big(j))out^=*vars[low(y)];
                }
                if(out)z.active.push_back(&out);
            }
        }
        abort();
    }

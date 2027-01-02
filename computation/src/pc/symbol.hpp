    struct Symbol{
        int d,b,c,f,n;
        const int *wt,*start;
        BWord rel[14][14],im[14];
        const vector<Rel5>* rels;
        const vector<Triple>* checks;
        Symbol(const K5& a):d(a.d),b(a.b),c(a.c),f(a.f),n(a.n),wt(a.wt),start(a.start),rels(a.rels),checks(a.checks){
            for(int j=0;j<n;j++)for(int s=0;s<n;s++){
                if(a.im[j][s])im[j][s]=BP(0);
                for(int i=0;i<=j;i++)if(a.rel[j][i][s])rel[j][i][s]=BP(0);
            }
        }
        BP& at(Loc5 p){return (p.i<0?im[p.j]:rel[p.j][p.i])[p.s];}
    void add(BWord& x,int i,BP a)const{
        if(i>=f){x[i]^=a;return;}
        if(i>=c){
            BP z=x[i]&a;x[i]^=a;
            for(int r=f;r<n;r++)x[r]^=rel[i][i][r]&z;
            return;
        }
        if(i>=b){
            BP z=x[i]&a;x[i]^=a;
            if(z)for(int r=c;r<n;r++)if(BP y=z&rel[i][i][r])add(x,r,y);
            return;
        }
        int end=i>=d?c:f;
        BP tail[14];
        for(int j=i+1;j<end;j++){tail[j]=x[j]&a;x[j]^=tail[j];}
        BP both=x[i]&a;x[i]^=a;
        if(both)mul(x,rel[i][i],both,start[wt[i]+1]);
        for(int j=i+1;j<end;j++)if(BP z=tail[j]){
            add(x,j,z);
            if(wt[j]+wt[i]<=5)mul(x,rel[j][i],z,start[wt[j]+wt[i]]);
        }
    }
    void mul(BWord& x,const BWord& y,BP mask=BP(0),int from=0)const{
        for(int i=from;i<n;i++)if(BP a=y[i]&mask)add(x,i,a);
    }
    BWord pair5(int j,int i)const{
        BWord a=rel[j][i];if(i!=j)a[j]=a[i]=BP(0);return a;
    }
    template<class F> void triple(int t,F fun)const{
        for(auto [j,i,r]:checks[t]){
            auto a=pair5(j,i);add(a,r,BP(0));
            BWord v;v[j]=BP(0);mul(v,pair5(i,r));
            fun(a,v);
        }
    }
    template<class F> void errors(int t,F fun)const{
        for(auto [j,i]:rels[t]){
            BWord a=im[j],v{};
            mul(a,im[i],BP(0),start[wt[i]]);
            if(i!=j){v=im[i];mul(v,im[j],BP(0),start[wt[j]]);}
            for(int s=start[t];s<n;s++)if(BP z=rel[j][i][s])mul(v,im[s],z,start[wt[s]]);
            fun(a,v);
        }
    }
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
    };
    bool symbolic(const Mid& mid,U* forms,int s,U& answer){
        Last last{};lastinit(last,mid,forms,s);
        Piv<u64> support;
        for(int i=0;i<=s;i++)for(int j=0;j<last.rows;j++)support.add(last.mat[i][j]);
        if(s+support.rank>=64)return false;
        int nvar=s+support.rank;
        Symbol a(*this);int k0=0;
        for(auto p:params[1]){
            auto& x=a.at(p);x.m.clear();U y=forms[k0++];
            if(y&1)x.m.push_back(0);
            BITS(b,y>>1)x.m.push_back(one(low(b)));
        }
        vector<BP> eq;
        BP val[128],y[128];int t=0,k1=0;
        auto observe=[&](BP x){
            U v=mid.seq[k1++];bool fresh=(v>>t)!=0;
            if(fresh)v^=big(t);
            BITS(b,v)x^=val[low(b)];
            if(fresh)val[t++]=move(x);
            else if(x)eq.push_back(move(x));
        };
        a.consistency(2,observe);a.image(2,observe);assert(t==mid.r&&k1==mid.m);
        for(int i=mid.n-1;i>=0;i--)if(mid.row[i]){
            y[i]=val[mid.mark[i]-1];
            BITS(v,mid.row[i]^big(i))y[i]^=y[low(v)];
            a.at(params[2][i])=y[i];
        }
        vector<BP> top;
        a.image(3,[&](BP x){top.push_back(move(x));});
        for(int j=0;j<last.rows;j++){
            BP p;
            BITS(v,last.projected[j])p^=top[low(v)];
            int r=s;
            for(int i=0;i<last.n;i++)if(support.b[i]){
                if(last.mat[0][j]&one(i))p.m.push_back(one(r));
                for(int k=0;k<s;k++)if(last.mat[k+1][j]&one(i))p.m.push_back(one(r)|one(k));
                r++;
            }
            p.sort();if(p)eq.push_back(move(p));
        }
        if(getenv("MON")){
            int degree=0;for(auto& x:eq)degree=max(degree,x.degree());
            cerr<<"Symbol "<<s<<" "<<support.rank<<" "<<eq.size()<<" "<<degree<<endl;
        }
        int e=last.free-support.rank;
        U count=Algebra::solve(move(eq),one(nvar)-1);
        assert(e>=0&&e<128&&count<=(~U(0)>>e));
        answer=count<<e;return true;
    }

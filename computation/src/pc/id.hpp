    // Ohne Bildänderung in Stufe eins ist y_Bild=0 eine Lösung
    // für jede konsistente Wahl der Relationen. Damit ist c(s)=0.
    bool identity_quadratic(const Mid& mid,U* forms,int s,U& answer){
        for(int i=0;i<shifts[1];i++)assert(!forms[i]);
        U original[128];copy_n(forms,params[1].size(),original);
        Poly q(s,0);
        if(tighten(mid,original,s,&q)!=s)return false;
        Last last{};lastinit(last,mid,forms,s);
        if(q.m+last.rows>63)return false;
        Piv<u64> support;
        for(int i=0;i<=s;i++)for(int j=0;j<last.rows;j++)support.add(last.mat[i][j]);
        if(s+support.rank>=64)return false;
        int n=s;
        for(int i=s;i<s+support.rank;i++)for(int l=0;l<s;l++)q.edge[i][l]=q.edge[l][i]=0;
        for(int i=0;i<last.n;i++)if(support.b[i]){
            for(int j=0;j<last.rows;j++){
                u64 t=one(q.m+j);
                if(last.mat[0][j]&one(i))q.single[n]^=t;
                for(int l=0;l<s;l++)if(last.mat[l+1][j]&one(i)){
                    q.near[n]|=one(l);q.near[l]|=one(n);
                    q.edge[n][l]^=t;q.edge[l][n]^=t;
                }
            }
            n++;
        }
        assert(n==s+support.rank);q.n=n;q.m+=last.rows;
        u64 cover=0;
        for(;;){
            int best=0,i0=-1;
            for(int i=0;i<n;i++)if(!(cover&one(i))){
                int deg=__builtin_popcountll(q.near[i]&~cover);
                if(deg>best){best=deg;i0=i;}
            }
            if(i0<0)break;
            cover|=one(i0);
        }
        int e=last.free-support.rank;
        int r=__builtin_popcountll(cover);
        if(getenv("TRACE"))cerr<<"Q "<<s<<" "<<support.rank<<" "<<q.m<<" "<<r<<" "<<e<<endl;
        if(min(r,q.m)>min(23,s-1))return false;
        U count=r<=q.m?q.split(cover):q.fourier();
        assert(e>=0&&e<128&&count<=(~U(0)>>e));
        answer=count<<e;return true;
    }

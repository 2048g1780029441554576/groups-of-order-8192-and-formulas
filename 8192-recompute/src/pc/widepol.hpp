struct WidePoly{
    static inline int pop128(U a){return __builtin_popcountll(u64(a))+__builtin_popcountll(u64(a>>64));}
    int n,m;u64 constant=0;
    u64 single[127]{},edge[127][127]; U near[127]{};
    explicit WidePoly(int x,int y):n(x),m(y){assert(x<127&&y<=48);}
    void add(int i,int j,u64 value){
        if(i<0)constant=value;
        else if(j<0)single[i]=value^constant;
        else{
            u64 q=value^constant^single[i]^single[j];
            if(q){edge[i][j]=edge[j][i]=q;near[i]|=big(j);near[j]|=big(i);}
        }
    }
    // Freie Belegung einer Knotenüberdeckung. Die verbleibenden
    // Gleichungen sind linear und werden gemeinsam gelöst.
    U split(U cover)const{
        U left=(big(n)-1)^cover;U total=0;
        for(U set=cover;;set=(set-1)&cover){
            u64 c=constant;
            LOOP(a,set){
                int i=low(a);c^=single[i];
                LOOP(b,near[i]&a)c^=edge[i][low(b)];
            }
            u64 rows[64]={};int free=0;
            LOOP(a,left){
                int i=low(a);u64 q=single[i];
                LOOP(b,near[i]&set)q^=edge[i][low(b)];
                while(q&&rows[low(q)])q^=rows[low(q)];
                if(q)rows[low(q)]=q;
                else free++;
            }
            while(c&&rows[low(c)])c^=rows[low(c)];
            if(!c)total+=big(free);
            if(!set)break;
        }
        return total;
    }
    // Charakterwert mit symmetrischer Polarmatrix. Ein hyperbolisches
    // Paar (i,j) trägt 2*(-1)^((a+u.x)(b+v.x)) bei.
    static __int128 character(U* mat,U linear,bool sign,int n){
        int pairs=0;U rest=big(n)-1;
        while(rest){
            int i=low(rest);rest^=big(i);
            U u=mat[i];
            if(!u){
                if(big(i)&linear)return 0;
                continue;
            }
            int j=low(u);u^=big(j);rest^=big(j);
            U v=mat[j]^big(i);pairs++;
            bool a=linear&big(i),b=linear&big(j);sign^=a&&b;
            if(a)linear^=v;
            if(b)linear^=u;
            linear^=u&v;
            LOOP(x,u)mat[low(x)]^=v^big(i);
            LOOP(x,v)mat[low(x)]^=u^big(j);
        }
        __int128 w=__int128(1)<<(n-pairs);
        return sign?-w:w;
    }
    U fourier()const{
        U rows[48][127],lin[48]={};
        for(int s=0;s<m;s++)fill_n(rows[s],n,0);
        for(int i=0;i<n;i++){
            LOOP(a,single[i])lin[low(a)]|=big(i);
            LOOP(v,near[i]){
                int j=low(v);
                LOOP(a,edge[i][j])rows[low(a)][i]|=big(j);
            }
        }
        __int128 sum=big(n);U mat[127],v[127]={},b=0;bool sign=0;
        for(u64 c=1;c<two(m);c++){
            int t=low(c);
            sign^=bool(constant&two(t));b^=lin[t];
            for(int i=0;i<n;i++)mat[i]=(v[i]^=rows[t][i]);
            sum+=character(mat,b,sign,n);
        }
        assert(sum>=0&&!(sum&(two(m)-1)));
        return U(sum)>>m;
    }
    U count(Stats& st)const{
        U cover=0;
        while(true){
            int best=0,i0=-1;
            for(int i=0;i<n;i++)if(!(cover&big(i))){
                int deg=pop128(near[i]&~cover);
                if(deg>best){best=deg;i0=i;}
            }
            if(i0<0)break;
            cover|=big(i0);
        }
        int r=pop128(cover);
        st.maxR=max(st.maxR,r);
        assert(!__builtin_add_overflow(st.work,two(min(r,m)),&st.work));
        U value=r<=m?split(cover):fourier();
#ifdef VERIFY
        if(m<=9)assert(value==fourier());
        if(r<=10)assert(value==split(cover));
        if(n<=10)assert(value==split(big(n)-1));
#endif
        return value;
    }
};

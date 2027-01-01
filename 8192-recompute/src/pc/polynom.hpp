#pragma once
struct Affine{
    static constexpr U one=U(1)<<127;
    U row[128]{};bool bad=false;
    void put(U x){
        while(x&~one){
            int i=low(x);
            if(row[i])x^=row[i];
            else{row[i]=x;return;}
        }
        bad|=x!=0;
    }
    void eval(U x){put((x&one)?(x^(one-1)):x);}
    // Eine affine Form je Variable. Der Index 0 bezeichnet die Konstante.
    int expand(U* solution,int n)const{
        int count=0;
        for(int i=n-1;i>=0;i--){
            if(!row[i])solution[i]=big(++count);
            else{
                U s=row[i]>>127;
                LOOP(y,row[i]&~one&~big(i))s^=solution[low(y)];
                solution[i]=s;
            }
        }
        return count;
    }
};
// In jeder Zeile steht die lineare Abhängigkeit vom Vektor (l,V→Z,W→U).
// Die Relationen der Zeilen bilden eine Basis des linken Kerns.
struct Residues{
    u64 basis[64]{},comb[64]{},constraints[48]{};
    int n=0,m=0;
    void add(u64 v){
        u64 c=two(n++);
        while(v){
            int i=high(v);
            if(!basis[i]){basis[i]=v;comb[i]=c;return;}
            v^=basis[i];c^=comb[i];
        }
        constraints[m++]=c;
    }
};
struct Poly{
    int n,m;u64 constant=0;
    u64 single[64]{},edge[64][64],near[64]{};
    explicit Poly(int x,int y):n(x),m(y){assert(x<64&&y<=48);}
    void add(int i,int j,u64 value){
        if(i<0)constant=value;
        else if(j<0)single[i]=value^constant;
        else{
            u64 q=value^constant^single[i]^single[j];
            if(q){edge[i][j]=edge[j][i]=q;near[i]|=two(j);near[j]|=two(i);}
        }
    }
    // Freie Belegung einer Knotenüberdeckung. Die verbleibenden
    // Gleichungen sind linear und werden gemeinsam gelöst.
    U split(u64 cover)const{
        u64 left=(two(n)-1)^cover;U total=0;
        for(u64 set=cover;;set=(set-1)&cover){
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
    static __int128 character(u64* mat,u64 linear,bool sign,int n){
        int pairs=0;u64 rest=two(n)-1;
        while(rest){
            int i=low(rest);rest^=two(i);
            u64 u=mat[i];
            if(!u){
                if(two(i)&linear)return 0;
                continue;
            }
            int j=low(u);u^=two(j);rest^=two(j);
            u64 v=mat[j]^two(i);pairs++;
            bool a=linear&two(i),b=linear&two(j);sign^=a&&b;
            if(a)linear^=v;
            if(b)linear^=u;
            linear^=u&v;
            LOOP(x,u)mat[low(x)]^=v^two(i);
            LOOP(x,v)mat[low(x)]^=u^two(j);
        }
        __int128 w=__int128(1)<<(n-pairs);
        return sign?-w:w;
    }
    U fourier()const{
        u64 rows[64][64],lin[64]={};
        for(int s=0;s<m;s++)fill_n(rows[s],n,0);
        for(int i=0;i<n;i++){
            LOOP(a,single[i])lin[low(a)]|=two(i);
            LOOP(v,near[i]){
                int j=low(v);
                LOOP(a,edge[i][j])rows[low(a)][i]|=two(j);
            }
        }
        __int128 sum=big(n);u64 mat[64],v[64]={},b=0;bool sign=0;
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
        u64 cover=0;
        while(true){
            int best=0,i0=-1;
            for(int i=0;i<n;i++)if(!(cover&two(i))){
                int deg=__builtin_popcountll(near[i]&~cover);
                if(deg>best){best=deg;i0=i;}
            }
            if(i0<0)break;
            cover|=two(i0);
        }
        int r=__builtin_popcountll(cover);
        st.maxR=max(st.maxR,r);
        assert(!__builtin_add_overflow(st.work,two(min(r,m)),&st.work));
        U value=r<=m?split(cover):fourier();
#ifdef VERIFY
        if(m<=9)assert(value==fourier());
        if(r<=10)assert(value==split(cover));
        if(n<=10)assert(value==split(two(n)-1));
#endif
        return value;
    }
};

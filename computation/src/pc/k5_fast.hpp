    // Polynome der zweiten Stufe. Die ersten sieben Variablen werden in
    // 128 Bitspuren tabelliert. Für die übrigen werden nur die gemischten
    // Terme mit den ersten sieben und die Koeffizienten benötigt.
    struct Quad{
        U base[128],mixed[64][128],lin[64]{},quad[64][64]{};
        int m;
        void calc(U* rhs,u64 j)const{
            copy_n(base,m,rhs);
            U z=0;
            BITS(a,j){
                int t=low(a);z^=lin[t];
                BITS(b,a&(a-1))z^=quad[t][low(b)];
                for(int r=0;r<m;r++)rhs[r]^=mixed[t][r];
            }
            BITS(x,z)rhs[low(x)]^=~U(0);
        }
    };
    void interpolate(Quad& q5,int s,U* forms,U* inputs,int m){
        assert(s<=62);
        q5.m=m;
        int idx=0;
        fill1(forms,inputs);
        middle([&](U x){q5.base[idx++]=x;});
        for(int i=7;i<s;i++){
            inputs[i]=~U(0);fill1(forms,inputs);inputs[i]=0;idx=0;
            middle([&](U x){
                x^=q5.base[idx];
                q5.mixed[i][idx]=x^-U(x&1);
                if(x&1)q5.lin[i]|=big(idx);
                idx++;
            });
        }
        int a[128],b0[128],len=0;
        U in[64]{};
        auto flush=[&](){
            fill1(forms,in);idx=0;
            middle([&](U x){
                x^=-U(q5.base[idx]&1);
                if(len<128)x&=big(len)-1;
                BITS(t,x)q5.quad[a[low(t)]][b0[low(t)]]|=big(idx);
                idx++;
            });
            for(int j=0;j<len;j++){
                int u=a[j],v=b0[j];q5.quad[u][v]^=q5.lin[u]^q5.lin[v];
            }
            len=0;fill_n(in,s,0);
        };
        for(int i=7;i<s;i++)for(int j=i+1;j<s;j++){
            in[i]|=big(len);in[j]|=big(len);
            a[len]=i;b0[len]=j;
            if(++len==128)flush();
        }
        if(len)flush();
    }
    // Rechte Seite der letzten Gleichung bei Zusatz einer Lösung des
    // homogenen mittleren Systems. Für die Interpolation U-Differenzen
    // zuerst rechts ausgleichen, damit Überträge in Y korrekt wegfallen.
    struct Last{
        int rows=0,n=0,free=0;
        u64 projected[64]{};
        u64 mat[64][64];
        int rank_at(u64 s,u64 rhs)const{
            u64 a[64],p[64]{};int r=0;
            copy_n(mat[0],rows,a);
            BITS(x,s){
                const u64* v=mat[1+low(x)];
                for(int i=0;i<rows;i++)a[i]^=v[i];
            }
            for(int i=0;i<rows;i++){
                u64 z=a[i]|(u64((rhs>>i)&1)<<n);
                while(z){
                    int j=low(z);
                    if(j==n)return -1;
                    if(!p[j]){p[j]=z;++r;break;}
                    z^=p[j];
                }
            }
            return free-r;
        }
    };
    void lastinit(Last& z,const Mid& mid,U* forms,int s){
        assert(s<=62&&mid.free<63);
        z.n=mid.free;
        z.free=mid.free+params[3].size();
        assert(z.free<127);
        for(int i=-1;i<s;i++){
            int t=0;
            for(auto p:params[1]){
                U x=forms[t++];at(p)=-U((x^(i<0?0:x>>(i+1)))&1);
            }
            t=0;for(auto p:params[2])at(p)=mid.ker[t++];
            t=mid.free;
            for(auto p:params[3])at(p)=big(t++);
            U observed[64];int n0=0;
            errors(2,[&](auto& a,auto& v){
                for(int r=f;r<n;r++){
                    U x=a[r]^v[r];
                    for(int j=c;j<f;j++)x^=v[j]&(a[j]^v[j])&rel[j][j][r];
                    observed[n0++]=x^-U(x>>127);
                }
            });
            if(i<0){
                assert(n0<64);
                Piv<U> piv;
                for(int j=0;j<n0;j++){
                    U comb=piv.add(observed[j]>>mid.free,big(j));
                    if(comb)z.projected[z.rows++]=comb;
                }
                z.free-=piv.rank;
            }
            for(int j=0;j<z.rows;j++){
                U x=0;BITS(a,z.projected[j])x^=observed[low(a)];
                assert(!(x>>mid.free));
                z.mat[1+i][j]=u64(x)^(i<0?0:z.mat[0][j]);
            }
        }
        clearset(2);clearset(3);
    }
    U speed(const Mid& mid,int s,U* forms,U* inputs,u64 maxval){
        Last z{};lastinit(z,mid,forms,s);
        Quad q5;
        bool interp=s>=12&&mid.m<=128;
        if(interp)interpolate(q5,s,forms,inputs,mid.m);
        U total=0;
#ifdef SAMPLE
        static thread_local mt19937_64 which(4097);
#endif
        for(u64 j=0;j<maxval;j+=128){
            u64 block=j;
#ifdef SAMPLE
            if(maxval<one(s))block=(j*(one(s)/maxval))|((which()%(one(s)/maxval))<<7);
#endif
            for(int i=7;i<s;i++)inputs[i]=-U(block>>i&1);
            U rhs[256],y[128];
            if(interp)q5.calc(rhs,block);
            else{
                fill1(forms,inputs);clearset(2);int i=0;
                middle([&](U x){rhs[i++]=x;});
            }
#ifdef VERIFY
            if(interp){
                fill1(forms,inputs);clearset(2);int i=0;
                middle([&](U x){assert(rhs[i++]==x);});
            }
#endif
            U mask=mid.solve(rhs,y,s<7?big(one(s))-1:~U(0));
            if(!mask)continue;
            if(!z.rows){
#ifndef VERIFY
                int many=__builtin_popcountll(u64(mask))+__builtin_popcountll(u64(mask>>64));
                increment(total,big(z.free),many);continue;
#endif
            }
            if(interp)fill1(forms,inputs);
            U residual[64];int idx=0;
            for(auto p:params[2])at(p)=y[idx++];
            idx=0;image(3,[&](U x){residual[idx++]=x;});
            u64 value[128]{};
            for(int i=0;i<z.rows;i++){
                U x=0;BITS(a,z.projected[i])x^=residual[low(a)];
                BITS(a,x&mask)value[low(a)]|=one(i);
            }
#ifdef VERIFY
            U X[128];idx=0;for(auto p:params[1])X[idx++]=at(p);
#endif
            BITS(a,mask){
                int t=low(a);int w=z.rank_at(block+t,value[t]);
#ifdef VERIFY
                int w2=top(mid,y,X,t);
                if(w2!=w){cerr<<"Widerspruch letzte Stufe "<<w<<" / "<<w2<<endl;abort();}
                clearset(3);
#endif
                if(w>=0)increment(total,big(w));
            }
        }
        return total;
    }

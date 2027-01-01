    // Zweite Stufe. Die linke Seite für (y,J) ist von der Wahl der
    // erststufigen Lösung unabhängig. Ein Zeilenschema wird pro g gespeichert.
    struct Mid{
        int m,n,r=0,free=0,pivot[128]{},mark[128]{};
        U seq[256]{},ker[128]{};
        void add(U x){
            assert(m<256);
            U z=0;
            while(x){
                int j=low(x);
                if(!row[j]){row[j]=x;pivot[r]=j;mark[j]=r+1;z|=big(r++);break;}
                x^=row[j];z^=big(mark[j]-1);
            }
            seq[m++]=z;
        }
        U row[128]{};
        void finish(){
            for(int j=n-1;j>=0;j--){
                if(!row[j])ker[j]=big(free++);
                else BITS(x,row[j]^big(j))ker[j]^=ker[low(x)];
            }
            assert(n==r+free);
        }
        U solve(U* rhs,U* result,U mask)const{
            U val[128];int t=0;
            for(int i=0;i<m;i++){
                U x=rhs[i],z=seq[i];
                bool fresh=(z>>t)!=0;
                if(fresh)z^=big(t);
                BITS(v,z)x^=val[low(v)];
                if(fresh)val[t++]=x;
                else if(!(mask&=~x))return 0;
            }
            assert(t==r);
            for(int j=n-1;j>=0;j--){
                U a=0;
                if(row[j]){
                    a=val[mark[j]-1];
                    BITS(x,row[j]^big(j))a^=result[low(x)];
                }
                result[j]=a;
            }
            return mask;
        }
    };
    void fill1(const U* forms,const U* inputs){
        int i=0;
        for(auto p:params[1]){
            U v=forms[i++],x=-U(v&1);
            BITS(a,v>>1)x^=inputs[low(a)];
            at(p)=x;
        }
    }
    template<class F> void middle(F fun)const{
        consistency(2,fun);image(2,fun);
    }
    int top(const Mid& mid,U* y,U* X,int idx){
        int a=0;
        for(auto p:params[1])at(p)=-U(X[a++]>>idx&1);
        a=0;for(auto p:params[2]){at(p)=mid.ker[a]^-U(y[a]>>idx&1);a++;}
        a=mid.free;
        assert(a+params[3].size()<127);
        for(auto p:params[3])at(p)=big(a++);
        Affine sol;int rk=0;
        image(3,[&](U x){sol.eval(x);});
        if(sol.bad)return -1;
        for(int i=0;i<a;i++)rk+=sol.row[i]!=0;
        return a-rk;
    }
    #include "linear.hpp"
    #include "id.hpp"
    #include "k5_fast.hpp"
#ifdef AUDIT
    #include "k5_audit.hpp"
#endif
    U detail(const Diag& g,Affine eq,int r,Stats& st){
        diag(g);unitset(1);clearset(2);clearset(3);
        int nr=r-inner(eq,g);assert(nr>=0);
        image(1,[&](U x){eq.eval(x);});
        if(eq.bad)return 0;
        U forms[128];int s=eq.expand(forms,params[1].size());assert(s>=nr&&s<63);
#ifdef WECHSEL
        // Invertierbare affine Umparametrisierung s_i <- 1 + s_i + s_(i+1).
        for(size_t j=0;j<params[1].size();j++){
            U a=forms[j]>>1;
            forms[j]^=__builtin_parityll(u64(a))^((a<<2)&(big(s+1)-1));
        }
#endif
        st.maxN=max(st.maxN,s);st.maxR=max(st.maxR,nr);st.maxM=max(st.maxM,s-nr);
        assert(!__builtin_add_overflow(st.work,one(s),&st.work));
        U inputs[64]{};
        fill1(forms,inputs);unitset(2);
        Mid mid{};mid.m=0;mid.n=params[2].size();
        middle([&](U x){mid.add(x^(x&Affine::one?~U(0):0));});
        mid.finish();
        if(s>=12){s=tighten(mid,forms,s);clearset(2);if(s<0)return 0;} 
#ifdef AUDIT
        audit(mid,s,forms);
#endif
        U sum=0;
        int div=nr+shifts[2]+shifts[3];
        sum=reduced(g,mid,forms,s,nr);
#ifdef SAMPLE
        return 0;
#endif
        assert(div<127&&!(sum&(big(div)-1)));
        return sum>>div;
    }
    #include "split.hpp"
        u64 maxval=one(s);
#ifdef SAMPLE
        maxval=min(maxval,u64(SAMPLE));
        double t0=cpu();
        static thread_local mt19937_64 which(4097);
#endif
        for(int j=0;j<min(s,7);j++)for(int a=0;a<128;a++)if((a>>j)&1)inputs[j]|=big(a);
#ifndef DIRECT
        if(s>=6)sum=speed(mid,s,forms,inputs,maxval);
        else
#endif
        for(u64 j=0;j<maxval;j+=128){
            u64 block=j;
#ifdef SAMPLE
            if(maxval<one(s))block=(j*(one(s)/maxval))|((which()%(one(s)/maxval))<<7);
#endif
            for(int i=7;i<s;i++)inputs[i]=-U(block>>i&1);
            fill1(forms,inputs);clearset(2);clearset(3);
            int i=0;U rhs[256],y[128],X[128];
            middle([&](U x){rhs[i++]=x;});
            U mask=mid.solve(rhs,y,s<7?big(one(s))-1:~U(0));
            if(!mask)continue;
            i=0;for(auto p:params[1])X[i++]=at(p);
            BITS(v,mask){
                int w=top(mid,y,X,low(v));
                if(w>=0)increment(sum,big(w));
            }
        }
#ifdef SAMPLE
        if(maxval<one(s)) {
            double elapsed=cpu()-t0; extrap+=(one(s)/maxval-1)*elapsed;
            if(s>=20)cerr<<s<<" "<<nr<<" "<<g.a->is_id<<" "<<mid.free<<" "<<elapsed<<" "<<elapsed*(one(s)/maxval)<<endl;
            return 0;
        }
#endif
        return sum;
    }

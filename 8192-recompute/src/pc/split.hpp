#ifdef SYMBOL
    #include "symbol.hpp"
#endif
    U reduced(const Diag& g,const Mid& mid,U* forms,int s,int nr,int level=0){
        if(!nr&&g.a->is_id&&s>=10){
            U answer=0;
            if(identity_quadratic(mid,forms,s,answer))return answer;
        }
#ifdef SYMBOL
        if(s>=SYMSTART){U ans=0;if(symbolic(mid,forms,s,ans)){
#ifdef SYMCHECK
            if(s<=14)assert(rest(g,mid,forms,s,nr)==ans);
#endif
            return ans;
        }}
#endif
        if(s>=14&&!level){
            Poly q(s,0);
            int r=tighten(mid,forms,s,&q);clearset(2);
            if(r==-1)return 0;
            if(r>=0&&r<s)return reduced(g,mid,forms,r,nr,level);
            if(r==s&&q.m){
                u64 cover=0;
                for(;;){
                    int best=0,i0=-1;
                    for(int i=0;i<s;i++)if(!(cover&one(i))){
                        int deg=__builtin_popcountll(q.near[i]&~cover);
                        if(deg>best){best=deg;i0=i;}
                    }
                    if(i0<0)break;
                    cover|=one(i0);
                }
                int cc=__builtin_popcountll(cover);
                if(getenv("TRACE")&&s>=20)cerr<<"S "<<s<<" "<<q.m<<" "<<cc<<" "<<nr<<" "<<g.a->is_id<<endl;
                if(cc<=min(s-10,10)){
                    U sum=0;
                    for(u64 set=cover;;set=(set-1)&cover){
                        u64 c=q.constant;Affine e;U eqs[64]{};
                        BITS(a,cover)e.put(big(low(a))^((set&one(low(a)))?Affine::one:0));
                        BITS(a,set){
                            int i=low(a);c^=q.single[i];
                            BITS(b,q.near[i]&a)c^=q.edge[i][low(b)];
                        }
                        BITS(a,((one(s)-1)^cover)){
                            int i=low(a);u64 v=q.single[i];
                            BITS(b,q.near[i]&set)v^=q.edge[i][low(b)];
                            BITS(b,v)eqs[low(b)]|=big(i);
                        }
                        for(int i=0;i<q.m;i++)e.put(eqs[i]^((c>>i&1)?Affine::one:0));
                        if(!e.bad){
                            U v[64],nf[128];int h=e.expand(v,s);
                            for(size_t i=0;i<params[1].size();i++){
                                U x=forms[i]&1;BITS(y,forms[i]>>1)x^=v[low(y)];nf[i]=x;
                            }
                            clearset(2);clearset(3);
                            increment(sum,reduced(g,mid,nf,h,nr,1));
                        }
                        if(!set)break;
                    }
                    return sum;
                }
            }
        }
        return rest(g,mid,forms,s,nr);
    }
    U rest(const Diag& g,const Mid& mid,U* forms,int s,int nr){
        U sum=0,inputs[64]{};
        clearset(2);clearset(3);

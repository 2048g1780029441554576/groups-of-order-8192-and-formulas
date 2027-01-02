    // Ω(k) direkt auf dem linearen Raum der Paare (q,X) vor Quotient
    // nach I. Für injektives q ist M aus AX+XL=qM eindeutig.
    U joint(int k,const vector<U>& sol,const Poly& f,const Offset& act)const{
        if(!k)return simple(sol,f);
        assert(k*D<64 && k*r<30 && 2*D<=64);
        U total=0;
        bool trivial=true;
        for(int i=0;i<D;i++)if(s.A[i]!=b2(i))trivial=false;
        for(auto& [weight,L]:spare[k]){
            u64 piv[64]{},pre[64]{};
            vector<u64> ker;
            for(int j=0;j<k;j++)for(int i=0;i<D;i++){
                u64 y=s.A[i]<<(D*j),x=b2(D*j+i);
                EACH(l,L[j])y^=b2(D*lo(l)+i);
                while(y&&piv[lo(y)]){int v=lo(y);y^=piv[v];x^=pre[v];}
                if(y){piv[lo(y)]=y;pre[lo(y)]=x;}
                else ker.push_back(x);
            }
            // X -> X + qS ändert M um (P^-1)^t S+SL. Für A=1
            // ist bei injektivem q nur die Nullklasse möglich.
            SpanK<u32> diff;
            for(int j=0;j<k;j++)for(int i=0;i<r;i++){
                u32 u=0;
                for(int l=0;l<r;l++)if(trivial?l==i:bool(act.Q[b1(l)]&b1(i)))u^=b1(j*r+l);
                for(int l=0;l<k;l++)if(L[l]&b1(j))u^=b1(l*r+i);
                diff.add(u);
            }
            u32 mask=0;
            if(!trivial)for(int j=0;j<r*k;j++)if(!diff.p[j])mask|=b1(j);
            int mult=diff.r;
            U sub=0;
            for(u32 rep=0;rep<b1(pop(mask));rep++){
                u32 m=_pdep_u32(rep,mask);
                u64 z[64]{},off[64]{};U qq[64]{},cc[64]{};
                vector<U> basis,shift;
                vector<u64> extra;
                for(int l=0;l<int(sol.size());l++){
                    U q=sol[l],c=f.zero?0:f.lin[l];u64 x=0,y=0;
                    EACH(a,m)y^=((u64(q>>(D*(lo(a)%r)))&b.mask)<<(D*(lo(a)/r)));
                    while(y){
                        int i=lo(y);
                        if(piv[i]){x^=pre[i];y^=piv[i];}
                        else if(z[i]){y^=z[i];q^=qq[i];c^=cc[i];x^=off[i];}
                        else{z[i]=y;qq[i]=q;cc[i]=c;off[i]=x;break;}
                    }
                    if(!y){basis.push_back(q);shift.push_back(c);extra.push_back(x);}
                }
                if(!b.possible(basis,r))continue;
                for(u32 a=0;a<b1(2*k);a++){
                    auto mapX=[&](u64 x){
                        U w=0;
                        EACH(i,a)w^=U((x>>(D*(lo(i)/2)))&b.mask)<<(D*(lo(i)%2));
                        return w;
                    };
                    auto H=N;
                    for(auto x:ker)H.add(mapX(x));
                    auto p=f;p.zero=true;
                    p.lin=shift;p.pair.clear();p.pair.resize(basis.size());
                    for(unsigned l=0;l<shift.size();l++){
                        p.lin[l]=H.rem(p.lin[l]^mapX(extra[l]));p.zero&=!p.lin[l];
                    }
                    // Die lineare Auswertung benötigt keine gemischten Terme.
                    auto tmp=*this;tmp.N=H;
                    inc(sub,tmp.simple(basis,p),b3(int(ker.size())+mult));
                }
            }
            inc(total,sub,weight);
        }
        U den=gl(k)*b3((2+r)*k);assert(total%den==0);return total/den;
    }
    U simple(const vector<U>& sol,const Poly& f)const{
        if(sol.size()>=10)return Mass(b,r,sol,N,f).count();
        U x=0,c=0,out=0;
        for(u32 i=1;i<b1(sol.size());i++){
            int t=lo(i);x^=sol[t];if(!f.zero)c^=f.lin[t];
            if(!b.inject(x,r))continue;
            auto eq=N;
            for(int j=0;j<r;j++){
                U u=u64(x>>(D*j))&b.mask;
                eq.add(u);eq.add(u<<D);
            }
            if(!eq.add(c))inc(out,b3(2*D-eq.r));
        }
        return out;
    }

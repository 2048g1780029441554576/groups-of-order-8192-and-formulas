#pragma once
#include "polynom.hpp"
#ifdef WIDE
#include "widepol.hpp"
#endif
struct Maps{u32 G[8]{},H[6]{},R[5]{},Q[4]{};u64 mult=0;};
// Bis zu 128 verschiedene Belegungen der Relatoren und Erzeugerbilder
// gleichzeitig. V ist fest. Jede folgende Koordinate ist eine Bitspalte.
struct Packed{
    using B=U;
    struct Word{u32 x=0;B w[6]{},z[5]{},u[4]{};};
    int d,e,h,k,D;
    const Central& p;
    u32 q[36]{},com[6][6]{},T[5]{},C[5][8]{},sw[6][9]{};
    // Indizes der unbekannten Relatoranteile und Scherungen
    int f,a,b,c,nvar;
    B vals[128];
    Packed(const Central& pc,const u32* row,const u32* top,int h0,int k0):
        d(pc.d),e(pc.e),h(h0),k(k0),D(pc.D),p(pc){
        for(int i=0;i<D;i++)q[i]=pc.rel[pc.v[i]][pc.u[i]].word>>d;
        for(int j=0;j<e;j++)for(int l=0;l<=d;l++)
            for(int s=0;s<h;s++)if(row[s]&bit(j*(d+1)+l))sw[j][l]|=bit(s);
        int idx=0;
        for(int j=0;j<e;j++)for(int i=0;i<j;i++,idx++)
            for(int l=0;l<k;l++)if(top[l]&bit(idx))com[j][i]|=bit(l);
        for(int s=0;s<h;s++){
            for(int i=0;i<d;i++,idx++)for(int l=0;l<k;l++)if(top[l]&bit(idx))C[s][i]|=bit(l);
            for(int l=0;l<k;l++)if(top[l]&bit(idx))T[s]|=bit(l);
            ++idx;
        }
        f=D*h;a=f+e*(d+1)*k;b=a+d*e;c=b+e*h;nvar=c+h*k;
        assert(nvar<127);
    }
    void units(){for(int i=0;i<nvar;i++)vals[i]=big(i);}
    static void toggle(B* u,u32 v,B m){LOOP(y,v)u[low(y)]^=m;}
    void z(Word& l,int j,B mask)const{
        toggle(l.u,T[j],mask&l.z[j]);l.z[j]^=mask;
    }
    void zs(Word& l,u32 j,B mask)const{LOOP(s,j)z(l,low(s),mask);}
    void addf(Word& l,int j,int i,B mask)const{
        auto src=vals+f+k*(j*(d+1)+i);
        for(int s=0;s<k;s++)l.u[s]^=src[s]&mask;
    }
    void w(Word& l,int j,B mask)const{
        if(!mask)return;
        for(int i=j+1;i<e;i++)toggle(l.u,com[i][j],l.w[i]&mask);
        B both=l.w[j]&mask;
        if(both){zs(l,sw[j][d],both);addf(l,j,d,both);}
        l.w[j]^=mask;
    }
    void tail(Word& l,const Word& r)const{
        for(int j=0;j<e;j++)w(l,j,r.w[j]);
        for(int j=0;j<h;j++)z(l,j,r.z[j]);
        for(int j=0;j<k;j++)l.u[j]^=r.u[j];
    }
    void conjugate(Word& l,int i)const{
        for(int j=0;j<h;j++)toggle(l.u,C[j][i],l.z[j]);
        for(int j=0;j<e;j++)if(l.w[j]){
            addf(l,j,i,l.w[j]);zs(l,sw[j][i],l.w[j]);
        }
    }
    void rel(Word& l,int ij)const{
        LOOP(s,q[ij])w(l,low(s),~B(0));
        for(int j=0;j<h;j++)z(l,j,vals[ij*h+j]);
    }
    // Einfügen von x_i: erst Gleichheit, dann den abgespaltenen V-Rest
    // aufsteigend wieder einsetzen, jeweils gefolgt vom Kommutator.
    void x(Word& l,int i)const{
        u32 suffix=l.x&(~0u<<i);
        conjugate(l,i);l.x^=bit(i);
        if(!suffix)return;
        Word out{};out.x=l.x;
        if(suffix&bit(i)){rel(out,i);suffix^=bit(i);}
        LOOP(s,suffix){
            int j=low(s);conjugate(out,j);rel(out,p.index[i][j]);
        }
        tail(out,l);l=out;
    }
    Word multiply(Word l,const Word& r)const{
        LOOP(s,r.x){x(l,low(s));}
        tail(l,r);return l;
    }
    Word pair(int j,int i)const{
        Word l{};if(j!=i)l.x=bit(i)|bit(j);
        rel(l,p.index[i][j]);return l;
    }
    void consistency(Affine& eq)const{
        for(int j=0;j<d;j++)for(int i=0;i<=j;i++)for(int t=0;t<=i;t++){
            Word l=pair(j,i),r{bit(j)};x(l,t);r=multiply(r,pair(i,t));
            assert(l.x==r.x);
            for(int s=0;s<e;s++)assert(l.w[s]==r.w[s]);
            for(int s=0;s<h;s++)assert(l.z[s]==r.z[s]);
            for(int s=0;s<k;s++)eq.eval(l.u[s]^r.u[s]);
        }
    }
    // Die Bilder auf den Diagonalblöcken sind fest vorgegeben. Die
    // Scherungen sitzen direkt in Zielkoordinaten, ohne Basisrückzug.
    void errors(const Maps& m,Affine* eq,B* residual)const{
        Word X[8],W[6],Z[5];
        for(int i=0;i<d;i++){
            X[i].x=m.G[i];copy_n(vals+a+i*e,e,X[i].w);
        }
        for(int i=0;i<e;i++){
            toggle(W[i].w,m.H[i],~B(0));copy_n(vals+b+i*h,h,W[i].z);
        }
        for(int i=0;i<h;i++){
            toggle(Z[i].z,m.R[i],~B(0));copy_n(vals+c+i*k,k,Z[i].u);
        }
        if(eq){
            for(int j=0;j<e;j++)for(int i=0;i<=d;i++){
                Word l=W[j],r{};
                if(i==d)tail(l,W[j]);
                else{
                    // w^x mit beliebigem W-Anteil des Bildes von x.
                    LOOP(u,X[i].x)conjugate(l,low(u));
                    LOOP(u,m.H[j])for(int v=0;v<e;v++)
                        toggle(l.u,com[max(low(u),v)][min(low(u),v)],X[i].w[v]);
                    r=W[j];
                }
                LOOP(y,sw[j][i])tail(r,Z[low(y)]);
                for(int s=0;s<k;s++)toggle(r.u,m.Q[s],vals[f+k*(j*(d+1)+i)+s]);
                for(int s=0;s<h;s++)assert(l.z[s]==r.z[s]);
                for(int s=0;s<k;s++)eq->eval(l.u[s]^r.u[s]);
            }
        }
        for(int ij=0;ij<D;ij++){
            int i=p.u[ij],j=p.v[ij];
            Word l=multiply(X[j],X[i]),r=i==j?Word{}:multiply(X[i],X[j]);
            LOOP(y,q[ij])tail(r,W[low(y)]);
            for(int t=0;t<h;t++){
                B mask=vals[ij*h+t];
                LOOP(y,m.R[t])z(r,low(y),mask);
                for(int s=0;s<k;s++)r.u[s]^=Z[t].u[s]&mask;
            }
            assert(l.x==r.x);
            for(int s=0;s<e;s++)assert(l.w[s]==r.w[s]);
            for(int s=0;s<h;s++){
                if(eq)eq->eval(l.z[s]^r.z[s]);
                else assert(l.z[s]==r.z[s]);
            }
            if(residual)for(int s=0;s<k;s++)residual[ij*k+s]=l.u[s]^r.u[s];
        }
    }
};
struct Automorphisms:Packed{
    Affine consist;
    Automorphisms(const Central& pc,const u32* row,const u32* top,int he,int ke)
        : Packed(pc,row,top,he,ke){
        units();consistency(consist);
        // Von W- und Z-Erzeugern abhängige Wahl der Präsentation:
        // h*e bzw. h*k Koeffizienten von g und f auf null setzen.
        Conditions w0,z0;
        for(int i=D-1;i>=0;i--){
            int r=w0.rank;w0.put(q[i]);
            if(w0.rank!=r)for(int j=0;j<h;j++)consist.put(big(i*h+j));
        }
        for(int j=0;j<e;j++)for(int i=d;i>=0;i--){
            int r=z0.rank;z0.put(sw[j][i]);
            if(z0.rank!=r)for(int s=0;s<k;s++)consist.put(big(f+k*(j*(d+1)+i)+s));
        }
        assert(w0.rank==e&&z0.rank==h);
    }
    bool valid()const{return !consist.bad;}
    struct Wide{
        U basis[128]{};u64 comb[128]{},constraints[48]{};int n=0,m=0;
        void add(U x){assert(n<48);u64 y=two(n++);while(x){int i=high(x);if(!basis[i]){basis[i]=x;comb[i]=y;return;}x^=basis[i];y^=comb[i];}constraints[m++]=y;}
    };
    void quotient(const Maps& m,Wide& res)const{
        int u=D*k,v=u+d*h;
        assert(v+e*k<=128&&u<=48);
        u32 moved[8][5]={};
        for(int i=0;i<d;i++)for(int j=0;j<h;j++)
            LOOP(y,m.G[i])moved[i][j]^=C[j][low(y)];
        for(int ij=0;ij<D;ij++){
            int i=p.u[ij],j=p.v[ij];
            u32 gi=m.G[i],gj=m.G[j];u64 sym=0;
            LOOP(xx,gi)LOOP(yy,gj){
                int r=low(xx),s=low(yy);
                if(i==j?r<=s:r!=s)sym^=two(p.index[r][s]);
            }
            for(int t=0;t<k;t++){
                U y=0;
                LOOP(x,sym)y^=big(low(x)*k+t);
                for(int s=0;s<k;s++)if(m.Q[s]&bit(t))y^=big(ij*k+s);
                for(int r=0;r<h;r++){
                    if(i==j){
                        if((moved[i][r]^T[r])&bit(t))y^=big(u+i*h+r);
                    }else{
                        if(moved[i][r]&bit(t))y^=big(u+j*h+r);
                        if(moved[j][r]&bit(t))y^=big(u+i*h+r);
                    }
                }
                LOOP(x,q[ij])y^=big(v+low(x)*k+t);
                res.add(y);
            }
        }
    }
    U evaluate(const Maps& g,Stats& st){
        units();Affine eq=consist;
        errors(g,&eq,nullptr);if(eq.bad)return 0;
        U forms[128];
        int n=eq.expand(forms,nvar);assert(n<127);
        Wide res;quotient(g,res);
        st.maxN=max(st.maxN,n);st.maxM=max(st.maxM,res.m);
        assert(n+res.m<127);
        U solutions=big(n);
        if(res.m){
            #ifdef WIDE
            WidePoly pol(n,res.m);
#else
            Poly pol(n,res.m);
#endif
            U inputs[127]={};int len=0;
            int first[128],second[128];
            auto flush=[&](){
                if(!len)return;
                for(int t=0;t<nvar;t++){
                    U v=(forms[t]&1)?~U(0):0;
                    LOOP(y,forms[t]>>1)v^=inputs[low(y)];
                    vals[t]=v;
                }
                U err[48];errors(g,nullptr,err);
                u64 values[128]={};
                for(int s=0;s<res.m;s++){
                    U b=0;
                    LOOP(y,res.constraints[s])b^=err[low(y)];
                    if(len<128)b&=big(len)-1;
                    LOOP(y,b)values[low(y)]|=two(s);
                }
                for(int t=0;t<len;t++)pol.add(first[t],second[t],values[t]);
                len=0;fill_n(inputs,n,0);
            };
            auto test=[&](int i,int j){
                if(i>=0)inputs[i]|=big(len);
                if(j>=0)inputs[j]|=big(len);
                first[len]=i;second[len++]=j;
                if(len==128)flush();
            };
            test(-1,-1);
            for(int i=0;i<n;i++)test(i,-1);
            for(int i=0;i<n;i++)for(int j=0;j<i;j++)test(i,j);
            flush();
#ifdef VERIFY
            // Viele nichttriviale Summen außerhalb der Interpolationstabelle.
            mt19937_64 rg(4096);
            for(int i=0;i<n;i++)inputs[i]=U(rg())<<64|rg();
            for(int t=0;t<nvar;t++){
                U x=(forms[t]&1)?~U(0):0;
                LOOP(y,forms[t]>>1)x^=inputs[low(y)];
                vals[t]=x;
            }
            U observed[48];errors(g,nullptr,observed);
            for(int s=0;s<res.m;s++){
                U value=(pol.constant&two(s))?~U(0):0;
                for(int i=0;i<n;i++){
                    if(pol.single[i]&two(s))value^=inputs[i];
                    LOOP(y,pol.near[i]&(two(i)-1))
                        if(pol.edge[i][low(y)]&two(s))value^=inputs[i]&inputs[low(y)];
                }
                LOOP(y,res.constraints[s])value^=observed[low(y)];
                assert(!value);
            }
#endif
            solutions=pol.count(st);
        }
        // Unbeschränkte Parameter l und tiefe Scherungen liefern zusammen
        // 2^(dh+ek+m) Lösungen. Die unabhängigen Liftwahlen haben
        // de + dh + ek Bits nach der Normierung von W und Z.
        U mass=solutions<<res.m;
        assert(!(mass&(two(d*e)-1)));
        return mass>>(d*e);
    }
};

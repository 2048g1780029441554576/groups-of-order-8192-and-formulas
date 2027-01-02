// Eingebunden in Pc. Zweite Fixpunktrechnung mit Gitterwerten aus b2, Lemma Tafel.
// Keine Wortoperationen, keine Quotientenbasis. Auf T verwenden wir die Gleichungen
// von Ebenen statt ihrer RREF-Liste.
z tafel(z g,int h)const{
    const u mask=(1u<<b)-1;
    auto B=[&](u p,u w0){
        u tags=0;
        for(int i=0;i<t;i++){
            u x=0;
            for(u a0=p;a0;a0&=a0-1)x^=sy[i]>>(2*bit0(a0));
            tags|=parity(x&w0)<<i;
        }
        return tags;
    };
    auto S=[&](u w0){return B(1u<<d,w0);};
    auto phi=[&](u p,u l){
        u val=0;
        for(u i=p&mask;i;i&=i-1)for(u j=l&mask;j;j&=j-1){
            if(bit0(i)<bit0(j))continue;
            int k=m[bit0(i)][bit0(j)];
            val^=((q[0]>>k)&1)|(((q[1]>>k)&1)<<1);
        }
        return val;
    };
    // Werte in M als W + 4*T. Die Überträge werden gleichzeitig für alle Zeilen berechnet.
    auto addM=[&](u x,u y){return x^y^(S(x&y&3)<<2);};
    auto negM=[&](u x){return x^(S(x&3)<<2);};
    u sq[16]={};
    for(u x=1;x<=mask;x++){
        u y=1u<<topbit(x),p=x^y;
        u r=phi(y,y),move=0,old=0;
        for(u l=p;l;l&=l-1){
            u i=l&-l,v=phi(y,i);
            u single=addM(negM(addM(sq[i],r)),phi(i^y,i^y))^(B(i,v)<<2);
            move=addM(move,single)^(B(old,v)<<2);old^=i;
        }
        sq[x]=addM(addM(sq[p],r),move)^(B(p,phi(y,p))<<2);
        assert((sq[x]&3)==phi(x,x));
        if(__builtin_popcount(x)<=2)assert(sq[x]<4);
    }
    u points[45]{},dest[45]{},A[4]{0,4,4,4};
    w actQ[45]{},Q[2]{},off[3]{};
    for(int j=0;j<D;j++){
        u x=points[j]=(1u<<a[j])|(1u<<c[j]);
        u y=dest[j]=act(g,d,x),p=phi(x,x),r=phi(y,y);
        if(A[p]!=4)assert(A[p]==r);
        A[p]=r;
        for(int i=0;i<2;i++)if(p>>i&1)Q[i]|=w(1)<<j;
        // Interpolation einer Quadrik aus ihrem Gitter.
        for(u l=y;l;l&=l-1){
            int i=bit0(l);
            if(parity(y))actQ[i]|=w(1)<<j;
            for(u k=l&(l-1);k;k&=k-1)actQ[m[i][bit0(k)]]|=w(1)<<j;
        }
    }
    if(A[1]==4)A[1]=A[2]^A[3];
    if(A[2]==4)A[2]=A[1]^A[3];
    A[3]=A[1]^A[2];assert(A[3]&&A[1]<4&&A[2]<4);
    for(int j=0;j<D;j++){
        u x=points[j],y=dest[j];
        u src=phi(x,x),target=sq[y&mask];
        assert((target&3)==A[src]);
        u v=(target>>2)^(src==3?S(A[1]&A[2]):0);
        if(a[j]!=c[j]){
            u l=phi(col(g,d,a[j]),col(g,d,c[j]));
            v^=S(l)^B(y,l);
        }
        for(;v;v&=v-1)off[bit0(v)]^=w(1)<<j;
    }
    z result=0;
    for(int normal=(t==h?0:1);normal<(t==h?1:1<<t);normal++){
        u row[3]{},coupling[3]{},moves[3]{};
        int j=0;
        for(int l=t-1;l>=0;l--)if(!normal||l!=topbit(normal)){
            row[j]=(1u<<l)^((normal>>l&1)?1u<<topbit(normal):0);
            coupling[j]=applyCols(sy,row[j]);j++;
        }
        assert(j==h);
        bool fixed=true;
        for(int i=0;i<h;i++){
            u next=0;
            for(int k=0;k<=d;k++)for(int l=0;l<2;l++)
                next|=parity(row[i]&B(k==d?1u<<d:col(g,d,k),A[1<<l]))<<(2*k+l);
            int k=0;
            while(k<(1<<h)&&applyCols(coupling,k)!=next)k++;
            if(k==(1<<h)){fixed=false;break;}
            moves[i]=k;
        }
        if(!fixed)continue;
        z rhs=0;
        z piv[128]={};
        int dimension=D*h;
        auto vanish=[&](z x){
            while(x){
                int j=topbit(x);
                if(!piv[j]){piv[j]=x;dimension--;return true;}
                x^=piv[j];
            }
            return false;
        };
        for(int i=0;i<h;i++){
            rhs|=z(applyCols(off,row[i]))<<(D*i);
            for(w x:Q)vanish(z(x)<<(D*i));
            for(int l=0;l<D;l++){
                z v=z(actQ[l])<<(D*i);
                for(int k=0;k<h;k++)if(moves[k]>>i&1)v^=z(1)<<(D*k+l);
                vanish(v);
            }
        }
        for(int k=0;k<d;k++)for(u w0:{1u,2u}){
            z v=0;
            for(int l=0;l<D;l++)if(points[l]>>k&1){
                u y=S(w0)^B(points[l],w0);
                for(int i=0;i<h;i++)if(parity(y&row[i]))v|=z(1)<<(i*D+l);
            }
            vanish(v);
        }
        if(!vanish(rhs))plusEq(result,z(1)<<dimension);
    }
    return result;
}

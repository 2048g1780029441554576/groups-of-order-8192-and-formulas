    // Für die Verträglichkeit der zweiten Stufe alle Linearkombinationen
    // bestimmen, bei denen der quadratische Teil verschwindet.
    int tighten(const Mid& mid,U* forms,int s,Poly* poly=nullptr){
        assert(s<63&&mid.m<=256);
        int n=s*(s-1)/2;
        U coeff[256][16]{};U singleton[256]{},inputs[64]{};
        int left[128],right[128],cnt=0,block=-1;
        auto measure=[&](){
            fill1(forms,inputs);clearset(2);
            U val[128],rhs[256];int k=0,t=0;
            middle([&](U x){rhs[k++]=x;});assert(k==mid.m);
            for(int i=0;i<k;i++){
                U x=rhs[i],v=mid.seq[i];bool fresh=(v>>t)!=0;
                if(fresh)v^=big(t);
                BITS(b,v)x^=val[low(b)];
                if(fresh){val[t++]=x;continue;}
                if(block<0){singleton[i]=x;continue;}
                U y=x;
                if(singleton[i]&1)y=~y;
                for(int j=0;j<cnt;j++){
                    U a=singleton[i];
                    if(((a>>(left[j]+1))^(a>>(right[j]+1)))&1)y^=big(j);
                }
                coeff[i][block]=y&(cnt==128?~U(0):big(cnt)-1);
            }
            assert(t==mid.r);
            fill_n(inputs,s,0);cnt=0;block++;
        };
        for(int i=0;i<s;i++)inputs[i]=big(i+1);
        measure();
        for(int i=0;i<s;i++)for(int j=0;j<i;j++){
            left[cnt]=i;right[cnt]=j;
            inputs[i]|=big(cnt);inputs[j]|=big(cnt);
            if(++cnt==128)measure();
        }
        if(cnt)measure();
        int basis[2016]{};Affine eq;
        for(int i=0;i<mid.m;i++){
            U x=singleton[i];bool pivot=false;
            for(int b=0;b<block&&!pivot;b++)while(coeff[i][b]){
                int j=128*b+low(coeff[i][b]);assert(j<n);
                if(!basis[j]){basis[j]=i+1;pivot=true;break;}
                int k=basis[j]-1;
                x^=singleton[k];
                for(int l=b;l<block;l++)coeff[i][l]^=coeff[k][l];
            }
            singleton[i]=x;
            if(pivot&&poly){
                if(poly->m>=63)return -2;
                u64 bit=one(poly->m++);if(x&1)poly->constant^=bit;
                int p=0;
                for(int l=0;l<s;l++){
                    if((x^(x>>(l+1)))&1)poly->single[l]^=bit;
                    for(int j=0;j<l;j++,p++)if((coeff[i][p/128]>>(p%128))&1){
                        if(!(poly->near[l]&one(j)))poly->edge[l][j]=poly->edge[j][l]=0;
                        poly->near[l]|=one(j);poly->near[j]|=one(l);
                        poly->edge[l][j]^=bit;poly->edge[j][l]^=bit;
                    }
                }
            }
            if(!pivot){
                U row=(x>>1)&(big(s)-1);
                if(x&1)row^=(big(s)-1)|Affine::one;
                eq.put(row);
                if(eq.bad)return -1;
            }
        }
        U v[64];int r=eq.expand(v,s);
        if(r<s)for(size_t i=0;i<params[1].size();i++){
            U x=forms[i]&1;BITS(y,forms[i]>>1)x^=v[low(y)];forms[i]=x;
        }
        return r;
    }

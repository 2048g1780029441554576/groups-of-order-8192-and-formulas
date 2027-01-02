    // Zusätzliche Auswertung auf 128 unabhängigen Bitspuren je lösbarem
    // erstem System. Die Zählung selbst benutzt keinen Zufall.
    void audit(const Mid& mid,int s,U* forms){
        Last z{};lastinit(z,mid,forms,s);
        static thread_local mt19937_64 rng(20261230);
        auto randword=[&](){return (U(rng())<<64)|rng();};
        U in[32]{},rhs[128],base[32]{},other[32]{},freein[64]{};
        assert(s<=31);
        for(int i=0;i<s;i++)in[i]=randword();
        fill1(forms,in);
        for(auto p:params[2])at(p)=randword();
        for(auto p:params[3])at(p)=randword();
        // Alle unteren Überlappungen und Bilder, einschließlich derer, die
        // wegen der Gewichte keine Nebenbedingung mehr stellen.
        for(int j=0;j<n;j++)for(int i=0;i<=j;i++){
            int t=i==j?wt[j]+1:wt[i]+wt[j];
            Word5 a=im[j],v{};
            mul(a,im[i]);
            if(i!=j){v=im[i];mul(v,im[j]);}
            for(int r=0;r<n;r++)if(U x=rel[j][i][r])mul(v,im[r],x);
            for(int r=0;r<n&&wt[r]<=t+1;r++)assert(a[r]==v[r]);
            for(int u=0;u<=i;u++){
                auto lft=pair5(j,i);add(lft,u,~U(0));
                Word5 rt;rt[j]=~U(0);mul(rt,pair5(i,u));
                for(int r=0;r<(j<d?f:n);r++)assert(lft[r]==rt[r]);
            }
        }
        auto last=[&](U* val){
            int t=0;
            errors(2,[&](auto& a,auto& v){
                for(int r=f;r<n;r++){
                    U x=a[r]^v[r];
                    for(int j=c;j<f;j++)x^=v[j]&(a[j]^v[j])&rel[j][j][r];
                    val[t++]=x;
                }
            });
        };
        int i=0;
        middle([&](U x){rhs[i++]=x;});last(base);
        for(int j=0;j<mid.free;j++)freein[j]=randword();
        i=0;
        for(auto p:params[2]){BITS(x,mid.ker[i])at(p)^=freein[low(x)];i++;}
        for(auto p:params[3])at(p)^=randword();
        i=0;middle([&](U x){assert(rhs[i++]==x);});last(other);
        for(int j=0;j<z.rows;j++){
            U val=0;
            BITS(x,z.projected[j])val^=base[low(x)]^other[low(x)];
            for(int t=-1;t<s;t++){
                U delta=0;
                BITS(x,z.mat[t+1][j])delta^=freein[low(x)];
                val^=(t<0?delta:delta&in[t]);
            }
            assert(!val);
        }
        clearset(2);clearset(3);
    }

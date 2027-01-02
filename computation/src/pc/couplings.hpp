#pragma once
// Columns of the coupling equations for a scalar fourth layer.
// Once the parent is fixed, each block is linear in a row of T.
// The alternating columns do not depend on the chosen lower subspace.
struct Couplings {
    U mat[16][8],alt[16];
    int na=-1;
    void init(const Base& b){
        int e=b.e,d=b.d,m=b.m,D=b.D;
        assert(e*(d+D)<=128&&b.t<=15&&m*b.h<32);
        na=0;
        for(int i=0;i<e;i++)for(int j=i+1;j<e;j++){
            U v=U(b.E[j])<<((D+d)*i+d);
            v^=U(b.E[i])<<((D+d)*j+d);
            alt[na++]=v;
        }
        for(int t=0;t<b.t;t++){
            fill_n(mat[t],m,0);
            for(int j=0;j<e;j++){
                int off=j*(D+d);
                u32 u=b.syz[t]>>(m*j)&(unit(m)-1);
                for(int i=0;i<d;i++){
                    U x=(u>>d&1)?unit(i):0;
                    BITS(s,u&b.mask)x^=U(1)<<(d+mon[i][loBit(s)]);
                    mat[t][i]|=x<<off;
                }
                U x=u&b.mask;
                BITS(s,u&b.mask)x^=U(1)<<(d+mon[loBit(s)][loBit(s)]);
                mat[t][d]|=x<<off;
            }
        }
    }
    vector<Pair> possible(const Layer& layer){
        const auto& b=layer.b;
        if(b.t<4||b.e*(b.d+b.D)>128)return layer.possible();
        if(na<0)init(b);
        int n=b.m*b.h;
        assert(n+na<32);
        U piv[128];u32 repr[128];U used=0;
        vector<Pair> result;
        auto put=[&](U x,u32 w){
            while(x){
                int j=loBit(x);U mask=U(1)<<j;
                if(!(used&mask)){used|=mask;piv[j]=x;repr[j]=w;return;}
                x^=piv[j];w^=repr[j];
            }
            assert(w&(unit(n)-1));
            result.push_back({w&(unit(n)-1),w>>n});
        };
        for(int i=0;i<na;i++)put(alt[i],unit(n+i));
        for(int j=0;j<b.h;j++){
            U v[8]{};
            BITS(a,layer.Urow[j])for(int i=0;i<b.m;i++)v[i]^=mat[loBit(a)][i];
            for(int i=0;i<b.m;i++)put(v[i],unit(j*b.m+i));
        }
#ifdef CHECK_COLUMNS
        auto other=layer.possible();assert(other.size()==result.size());
        Piv<u32> orbit;
        for(auto p:other)orbit.add(p.chi|(p.alt<<n));
        for(auto p:result)assert(!orbit.rem(p.chi|(p.alt<<n)));
#endif
        return result;
    }
};

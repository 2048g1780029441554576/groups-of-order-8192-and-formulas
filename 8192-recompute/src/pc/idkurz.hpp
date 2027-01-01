#pragma once
// Der vertikale Stabilisator liefert eine affine Matrix B(s).
// Wahl der kleinsten der drei Summationsrichtungen nach linearen Kürzungen.
inline int reduce55(u32 (*in)[32],int h,int w,int m){
    int pivot[33*16];fill_n(pivot,w*m,-1);int k=0;
    for(int i=0;i<h;i++){
        auto v=in[i];
        for(int j=0;j<w;j++)while(v[j]){
            auto& p=pivot[j*m+loBit(v[j])];
            if(p<0){
                p=k;if(k!=i)copy_n(v,w,in[k]);k++;
                goto next55;
            }
            for(int a=j;a<w;a++)v[a]^=in[p][a];
        }
        next55:;
    }
    return k;
}
inline int rank55(const u32* row,int n,u32 rhs){
    u32 piv[32]{};int k=0;
    for(int i=0;i<n;i++){
        u32 v=row[i];
        while(v){
            auto& y=piv[loBit(v)];
            if(!y){k++;y=v;break;}
            v^=y;
        }
    }
    while(rhs){
        auto y=piv[loBit(rhs)];if(!y)return -1;
        rhs^=y;
    }
    return k;
}
inline U sum55(int n,int m,int r,const u64* bias,const u64 (*sh)[64],u64& work){
    assert(n<32&&r<=32&&m<=16&&m>0);
    u32 v[32][32],a[32][32];
    for(int j=0;j<r;j++){
        v[j][n]=bias[j];
        for(int i=0;i<n;i++)v[j][i]=sh[i][j];
    }
    int l=reduce55(v,r,n+1,m);
    if(!l)return U(1)<<(m+n);
    for(int i=0;i<n;i++)for(int j=0;j<l;j++)a[i][j]=v[j][i];
    int k=reduce55(a,n,l,m);
    U total=0;u32 cur[32]{};
    if(k<=m&&k<=l){
        for(int j=0;j<l;j++)cur[j]=v[j][n];
        work=one(k);
        for(u32 i=0;i<work;i++){
            if(i){auto b=a[loBit(i)];for(int j=0;j<l;j++)cur[j]^=b[j];}
            total+=one(m-rank55(cur,l,0));
        }
        return total<<(n-k);
    }
    if(l<m){
        work=one(l);
        u32 x=0;
        for(u32 i=0;i<work;i++){
            if(i){
                int j=loBit(i);x^=v[j][n];
                for(int s=0;s<k;s++)cur[s]^=a[s][j];
            }
            int z=rank55(cur,k,x);if(z>=0)total+=one(n-z);
        }
        return total<<(m-l);
    }
    u32 mat[16][32]{},rhs[16]{};
    for(int j=0;j<l;j++){
        BITS(y,v[j][n])rhs[loBit(y)]|=unit(j);
        for(int i=0;i<k;i++)BITS(y,a[i][j])mat[loBit(y)][i]|=unit(j);
    }
    work=one(m);u32 x=0;
    for(u32 i=0;i<work;i++){
        if(i){int j=loBit(i);x^=rhs[j];for(int s=0;s<k;s++)cur[s]^=mat[j][s];}
        int z=rank55(cur,k,x);if(z>=0)total+=one(n-z);
    }
    return total;
}

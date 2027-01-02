#pragma once
#include "k3_basis.hpp"
// Elemente von (V* + F2)^2, S jeweils an Bit 8.
using Col=array<u32,6>;
inline u32 part(u32 x,int i){return (x>>(9*i))&511;}
inline u32 rotateZ(u32 v,int op){
    u32 a=part(v,0),b=part(v,1),c=a^b;
    u32 x[]={a,b,a,c,b,c},y[]={b,a,c,b,c,a};return x[op]|(y[op]<<9);
}
inline u64 scramble(u64 a){
    a=(a^(a>>30))*UINT64_C(0xbf58476d1ce4e5b9);
    a=(a^(a>>27))*UINT64_C(0x94d049bb133111eb);
    return a^(a>>31);
}
inline int active(const Col& c){u32 x=0;for(auto u:c)x|=part(u,0)|part(u,1);return bit_width(x&255);}
inline bool fullZ(const Col& c){
    bool a=false,b=false,e=false;
    for(auto u:c){a|=part(u,0)!=0;b|=part(u,1)!=0;e|=part(u,0)!=part(u,1);}return a&&b&&e;
}
inline u32 sig2(u32 a,u32 b){return (!a)+2*(!b)+4*(a==b);}
struct Form{
    int a,r;
    Col b;
    u32 v[64]{},s[64]{},cnt[2][256]{};
    u64 key=0;
    Form(const Col& cols,int n):a(active(cols)),r(n),b(cols){
        for(u32 i=0;i<b1(r);i++){
            if(i)v[i]=v[i&(i-1)]^b[lo(i)];
            u32 x=part(v[i],0),y=part(v[i],1);
            s[i]=sig2(x&255,y&255)+8*(x>>8)+16*(y>>8);
            cnt[0][x&255]++;cnt[1][y&255]++;
        }
        // Punktfarben benutzen alle drei Projektionen B_1, B_2 und B_1+B_2.
        u32 hist[3][256][4]={};
        for(u32 i=0;i<b1(r);i++){
            u32 x=part(v[i],0)&255,y=part(v[i],1)&255;
            hist[0][x][s[i]>>3]++;hist[1][y][s[i]>>3]++;hist[2][x^y][s[i]>>3]++;
        }
        for(u32 i=0;i<b1(r);i++){
            u32 x=part(v[i],0)&255,y=part(v[i],1)&255;
            u32 c=s[i];
            for(int j=0;j<3;j++)for(int k=0;k<4;k++)c=c*73+hist[j][j==0?x:j==1?y:x^y][k];
            s[i]=c;key+=scramble(c);
        }
        u32 S[2]={},B[2][8]={};
        for(int i=0;i<r;i++)for(int j=0;j<2;j++){
            u32 x=part(b[i],j);if(x&256)S[j]|=b1(i);
            EACH(y,x&255)B[j][lo(y)]|=b1(i);
        }
        for(u32 i=0;i<b1(a);i++){
            u32 x=app(B[0],i),y=app(B[1],i),v0=S[0],v1=S[1],code=0;
            for(int j=0;j<4;j++){
                u32 z=(j&1?v0:0)^(j&2?v1:0);
                code=(code<<3)+(x==z)+2*(y==z)+4*((x^y)==z);
            }
            key+=scramble(5000000000ULL+code);
        }
    }
};
struct Iso{
    const Form& src;const Form& dst;
    struct State{
        u32 d[8]{},y[8]{},p[8]{};
        bool pair(u32 x,u32 z){
            if((x^z)&256)return false;
            x&=255;z&=255;
            while(x&&d[lo(x)]){int i=lo(x);x^=d[i];z^=y[i];}
            if(!x)return z==0;
            int k=lo(x);d[k]=x;y[k]=z;
            while(z&&p[lo(z)])z^=p[lo(z)];
            if(!z)return false;
            p[lo(z)]=z;return true;
        }
    };
    u32 avail[6][64]{},cnt[6]{},w[64]{};
    MatrixK P{},G{};
    Iso(const Form& s,const Form& t):src(s),dst(t){
        for(int i=0;i<s.r;i++)for(u32 j=1;j<b1(s.r);j++)if(s.s[b1(i)]==t.s[j])avail[i][cnt[i]++]=j;
    }
    template<class F> bool search(int i,const State& st,F& callback){
        if(i==src.r){
            for(int l=src.a-1;l>=0;l--){
                assert(st.d[l]);G[l]=st.y[l]^app(G.data(),st.d[l]^b1(l));
            }
            return callback(G,P);
        }
        assert(i>=0&&i<6);
        for(u32 j=0;j<cnt[i];j++){
            u32 x=avail[i][j];State next=st;
            u32 u=src.b[i],v=dst.v[x];
            if(!next.pair(part(u,0),part(v,0))||!next.pair(part(u,1),part(v,1)))continue;
            bool ok=true;
            for(u32 k=0;k<b1(i);k++){
                u32 z=x^w[k];w[k+b1(i)]=z;
                if(!z||src.s[k+b1(i)]!=dst.s[z]){ok=false;break;}
            }
            if(ok){P[i]=x;if(search(i+1,next,callback))return true;}
        }
        return false;
    }
    bool exists(){auto f=[](auto&,auto&){return true;};return search(0,{},f);}
};
inline Col rotateAll(Col c,int op){for(auto& x:c)x=rotateZ(x,op);return c;}
struct Pencil{
    Col b;int r,a;u64 order;
};
inline vector<Pencil> readK(int r){
    ifstream f("work/k3_K"+to_string(r));assert(f);
    Pencil p{};p.r=r;vector<Pencil> out;
    while(f>>p.a>>p.order){
        for(int i=0;i<r;i++)f>>p.b[i];
        assert(f&&active(p.b)==p.a);if(fullZ(p.b))out.push_back(p);
    }
    assert(f.eof());return out;
}

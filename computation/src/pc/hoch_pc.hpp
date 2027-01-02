#pragma once
#include "hoch_input.hpp"
#include <immintrin.h>
inline U big(int i){return U(1)<<i;}
inline int high(u64 x){return 63-__builtin_clzll(x);}
template<class T>int low(T x){return loBit(x);}
inline int parity(U x){return par(u64(x)^u64(x>>64));}
inline int pop(U x){return __builtin_popcountll(u64(x))+__builtin_popcountll(u64(x>>64));}
struct Aff{
    U row[128]{};bool bad=false;
    static constexpr U C=U(1)<<127;
    void put(U x){
        while(x&~C){int i=low(x);if(!row[i]){row[i]=x;return;}x^=row[i];}
        bad|=x!=0;
    }
    static U form(U x){return (x&C)?x^(C-1):x;}
    int solution(U* v,int n)const{
        int r=0;
        for(int i=n-1;i>=0;i--){
            if(!row[i])v[i]=big(++r);
            else{U x=row[i]>>127;BITS(z,row[i]&~C&~big(i))x^=v[low(z)];v[i]=x;}
        }
        return r;
    }
};
using Map=array<uint16_t,14>;
struct Diag{Map g{};u64 w;bool id;};
struct Word{U x[14]{};U& operator[](int i){return x[i];}U operator[](int i)const{return x[i];}};
struct PairH{int j,i;};
struct Loc{int j,i,s;};
struct PC{
    int n,c,d,wt[14]{},start[14]{},dim[14]{};
    Word rel[14][14],im[14];Map id{};
    vector<PairH> R[15],shift[15];
    vector<Loc> X[15],triples[15];
    int pos[14][14]{};
    PC(const Profile& a):n(a.n),c(a.c),d(a.d){
        for(int t=1;t<=c;t++){
            dim[t]=a.name[t-1]-'0';
            start[t+1]=start[t]+dim[t];
            fill(wt+start[t],wt+start[t+1],t);
        }
        for(int j=0;j<n;j++){
            id[j]=unit(j);
            for(int i=0;i<=j;i++){
                int w=j==i?wt[j]+1:wt[j]+wt[i];
                if(w<=c){pos[j][i]=pos[i][j]=R[w].size();R[w].push_back({j,i});}
                for(int s=0;s<=i;s++){
                    int z=j==i?wt[j]+1+wt[s]:i==s?wt[j]+wt[i]+1:wt[j]+wt[i]+wt[s];
                    if(z<=c)triples[z].push_back({j,i,s});
                }
            }
        }
        for(int t=1;t<=c-2;t++){
            for(int j=0;j<start[c-t+1];j++)for(int s=start[wt[j]+t];s<start[wt[j]+t+1];s++)
                shift[t].push_back({j,s});
            for(int w=2;w<=c-t;w++)for(auto [j,i]:R[w])
                for(int s=start[w+t];s<start[w+t+1];s++)X[t].push_back({j,i,s});
            assert(X[t].size()<127);
#ifdef WECHSEL
            reverse(shift[t].begin(),shift[t].end());
#endif
        }
    }
    // Einfügen einer Potenz mit Exponent a auf 128 unabhängigen Spuren.
    void add(Word& l,int i,U a,int end)const{
        const int u=wt[i];
        if(u==end){l[i]^=a;return;}
        int top=start[end-u+1];
        U suffix[14];
        for(int j=i+1;j<top;j++){suffix[j]=l[j]&a;l[j]^=suffix[j];}
        U both=l[i]&a;l[i]^=a;
        if(both)mul(l,rel[i][i],both,start[u+1],end);
        for(int j=i+1;j<top;j++)if(U x=suffix[j]){
            add(l,j,x,end);mul(l,rel[j][i],x,start[u+wt[j]],end);
        }
    }
    void mul(Word& l,const Word& r,U a,int from,int end)const{
        for(int i=from;i<start[end+1];i++)if(U x=r[i]&a)add(l,i,x,end);
    }
    Word pairword(int j,int i)const{
        Word a=rel[j][i];if(i!=j)a[j]=a[i]=~U(0);return a;
    }
    template<class F> void triple(int w,int end,F fun)const{
        for(auto [j,i,s]:triples[w]){
            auto a=pairword(j,i);add(a,s,~U(0),end);
            Word b;b[j]=~U(0);mul(b,pairword(i,s),~U(0),0,end);
            for(int r=start[end];r<start[end+1];r++)fun(a[r]^b[r]);
        }
    }
    template<class F> void errors(int t,F fun)const{
        for(int w=2;w<=c-t;w++)for(auto [j,i]:R[w]){
            int end=t+w;
            Word a=im[j],b;
            mul(a,im[i],~U(0),start[wt[i]],end);
            if(i!=j){b=im[i];mul(b,im[j],~U(0),start[wt[j]],end);}
            for(int r=start[w];r<start[end+1];r++)if(U x=rel[j][i][r])mul(b,im[r],x,start[wt[r]],end);
            for(int r=start[end];r<start[end+1];r++)fun(a[r]^b[r],r);
        }
    }
    U& at(Loc a){return rel[a.j][a.i][a.s];}
    void clear(int t){for(auto a:X[t])at(a)=0;}
    void images(const Map& g){
        for(int j=0;j<n;j++){im[j]={};BITS(a,u32(g[j]))im[j][low(a)]=~U(0);}
    }
    // Multiplikation der Bildwechsler nur bis zum aktuellen Abstand.
    void push(u32& x,int i,int end)const{
        int w=wt[i];u32 tail=x&((unit(start[end-w+1])-1)&~(unit(i+1)-1));
        x^=tail;bool both=x&unit(i);x^=unit(i);
        auto corr=[&](int j,int t){for(int s=start[t];s<start[end+1];s++)if(rel[j][i][s])push(x,s,end);};
        if(both&&w<end)corr(i,w+1);
        BITS(a,tail){int j=low(a);push(x,j,end);corr(j,w+wt[j]);}
    }
    Map prod(const Map& a,const Map& b,int t)const{
        Map v=a;
        for(int i=0;i<start[c];i++){
            int end=min(c,wt[i]+t);u32 x=a[i];
            BITS(b0,u32(b[i])^unit(i)){
                BITS(s,u32(a[low(b0)])&(unit(start[end+1])-1))push(x,low(s),end);
            }
            v[i]=x;
        }
        return v;
    }
    // Homogener Kern für eine weitere führende Zeile, noch ohne Nachschwänze.
    vector<u32> lines(int w){
        int m=R[w].size(),k=start[w];assert(m<32);
        for(int i=0;i<m;i++){
            auto [j,s]=R[w][i];rel[j][s]={};rel[j][s][k]=big(i);
        }
        Aff eq;
        triple(w,w,[&](U x){assert(!(x>>m));eq.put(x);});
        assert(!eq.bad);U sol[128];int t=eq.solution(sol,m);vector<u32> a(t);
        for(int i=0;i<m;i++)BITS(z,sol[i]>>1)a[low(z)]|=unit(i);
#ifdef WECHSEL
        reverse(a.begin(),a.end());
        for(int i=1;i<t;i++)a[i]^=a[i-1];
#endif
        u32 mask=0;for(int i=0;i<m;i++)if(wt[R[w][i].j]==w-1)mask|=unit(i);
        Piv<u32> check;for(auto u:a)check.add(u&mask);
        assert(check.rank==t);
        return a;
    }
    u32 transform(int w,const Map& g,u32 x)const{
        u32 y=0;
        for(int i=0;i<(int)R[w].size();i++){
            auto [j,s]=R[w][i];u32 v=0;
            if(j==s){BITS(a,u32(g[j]))v^=unit(pos[low(a)][low(a)]);}
            else BITS(a,u32(g[j]))BITS(b,u32(g[s]))if(low(a)!=low(b))v^=unit(pos[low(a)][low(b)]);
            if(par(v&x))y|=unit(i);
        }
        return y;
    }
};

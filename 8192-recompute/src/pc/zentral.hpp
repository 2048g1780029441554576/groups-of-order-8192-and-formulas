#pragma once
// Weg B. Gemeinsame Schnittstelle für Quadriken und deren Stabilisatoren.
// Die Kerne der Erweiterungen werden hier nur mit Wortrelationen bestimmt.
#include <bits/stdc++.h>
#include "../parents/aut_list.hpp"
using namespace std;
using u32=uint32_t;
using u64=uint64_t;
using U=__uint128_t;
inline void prepare(int){}
struct Input{int order,id,d;vector<int> q;};
template<class T> int high(T x){return 63-__builtin_clzll(x);}
template<> inline int high<U>(U x){return x>>64?64+high(u64(x>>64)):high(u64(x));}
inline int low(u32 x){return __builtin_ctz(x);}
inline int low(u64 x){return __builtin_ctzll(x);}
inline int low(U x){return u64(x)?low(u64(x)):64+low(u64(x>>64));}
inline u32 bit(int i){return u32(1)<<i;}
inline u64 two(int i){return u64(1)<<i;}
inline u64 one(int i){return two(i);}
inline U big(int i){return U(1)<<i;}
#define LOOP(x,val) for(auto x=(val);x;x&=x-1)
inline u32 lin(const u32* map,u32 x){u32 y=0;LOOP(a,x)y^=map[low(a)];return y;}
inline u32 pull(const u32* mat,int n,u32 f){
    u32 y=0;for(int i=0;i<n;i++)y|=__builtin_parity(f&mat[i])<<i;return y;
}
// Volle reduzierte Basis nach absteigenden Leitstellen.
vector<u32> reduced(vector<u32> rows){
    for(int i=0;i<int(rows.size());i++){
        auto p=max_element(rows.begin()+i,rows.end());
        assert(*p);swap(*p,rows[i]);
        u32 b=bit(high(rows[i]));
        for(int j=0;j<int(rows.size());j++)if(j!=i&&(rows[j]&b))rows[j]^=rows[i];
    }
    return rows;
}
struct Conditions{
    u32 r[32]={};int rank=0;
    void put(u32 a){
        while(a){
            u32& p=r[high(a)];if(p)a^=p;else{p=a;rank++;break;}
        }
    }
    vector<u32> kernel(int n)const{
        vector<u32> out;
        for(int i=0;i<n;i++)if(!r[i]){
            u32 x=bit(i);
            for(int j=i+1;j<n;j++)if(__builtin_parity(r[j]&x))x|=bit(j);
            out.push_back(x);
        }
        assert(int(out.size())+rank==n);
        return reduced(move(out));
    }
};
// Zentraler Anhang mit formal unabhängigen Bits. Jedes Vertauschen
// oder Quadrieren addiert eine lineare Form. Siehe klasse4mehr/gruppen.cpp.
struct Central{
    struct Elem{u32 word=0,form=0;};
    Elem rel[12][12]{};
    int d,e,m;
    int index[8][8]{},u[36]{},v[36]{},D=0;
    explicit Central(const Input& in):d(in.d),e(in.q.size()),m(d+1){
        auto place=[&](int i,int j){
            u[D]=i;v[D]=j;index[j][i]=index[i][j]=D;
            for(int l=0;l<e;l++)if(D<32&&(u32(in.q[l])&bit(D)))rel[j][i].word|=bit(d+l);
            D++;
        };
        for(int i=0;i<d;i++)place(i,i);
        for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)place(i,j);
    }
    void append(Elem& a,int i)const{
        u32 tail=a.word&(~0u<<i);
        if(!tail){a.word|=bit(i);return;}
        int j=high(tail);a.word^=bit(j);
        if(i!=j){append(a,i);append(a,j);}
        add(a,rel[j][i]);
    }
    void add(Elem& a,Elem b)const{
        LOOP(s,b.word)append(a,low(s));
        a.form^=b.form;
    }
    Elem pair(int j,int i)const{
        auto a=rel[j][i];if(j!=i)a.word|=bit(i)|bit(j);
        return a;
    }
    u32 error(int l,int j,int i)const{
        Elem a=pair(l,j),b{bit(l),0};
        append(a,i);add(b,pair(j,i));
        assert(a.word==b.word);return a.form^b.form;
    }
    vector<u32> lower(){
        for(int j=0;j<e;j++){
            rel[d+j][d+j].form=bit(j*m+d);
            for(int i=0;i<d;i++)rel[d+j][i].form=bit(j*m+i);
        }
        Conditions eq;
        for(int l=0;l<d;l++)for(int j=0;j<=l;j++)for(int i=0;i<=j;i++)eq.put(error(l,j,i));
        return eq.kernel(e*m);
    }
    // C und T in den hohen Bits, F in den tiefen. Alle Tripel mit
    // mindestens einem W. Tripel mit Z sind automatisch erfüllt.
    vector<u32> upper(const u32* z,int h,int k){
        int nf=0;
        for(int j=0;j<e;j++){
            for(int l=0;l<j;l++)rel[d+j][d+l]={0,bit(nf++)};
            for(int i=0;i<=d;i++){
                u32 w=0;
                for(int s=0;s<h;s++)if(z[s]&bit(j*m+i))w|=bit(d+e+s);
                rel[d+j][i==d?d+j:i]={w,0};
            }
        }
        assert(nf+h*m<32);
        for(int a=0;a<h;a++){
            int t=d+e+a;rel[t][t]={0,bit(nf+a*m+d)};
            for(int i=0;i<d;i++)rel[t][i]={0,bit(nf+a*m+i)};
        }
        Conditions eq;
        for(int l=d;l<d+e;l++){
            for(int j=0;j<d;j++){
                for(int i=0;i<=j;i++)eq.put(error(l,j,i));
                eq.put(error(l,l,j));
            }
            if(eq.rank>nf+h*m-k)return {};
        }
        auto w=eq.kernel(nf+h*m);
        for(u32 x:w)assert(x>>nf);
        return w;
    }
};
inline vector<u32> pc_kernel(const Input& p){return Central(p).lower();}

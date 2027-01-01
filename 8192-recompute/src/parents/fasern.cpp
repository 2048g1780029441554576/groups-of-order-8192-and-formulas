// Lifts above class-two parents E. Reads the output of eltern.cpp and klein.g.
// Compile with -DAUT to include the lower bound.
#define main decode_smallgrp
#include "eltern.cpp"
#undef main
#include <bit>
#include <sstream>
#ifdef AUT
#include "aut.hpp"
#endif
using u64=uint64_t;
struct Span {
    unsigned b[32]={}; int rank=0;
    void add(unsigned x){
        while(x){
            int k=__builtin_ctz(x);
            if(!b[k]){b[k]=x;rank++;return;}
            x^=b[k];
        }
    }
    unsigned project(unsigned x) const {
        for(int i=0;i<32;i++)if(x>>i&1)x^=b[i];
        return x;
    }
};
vector<unsigned> syzygies(int d,const vector<int>& q){
    if(d!=initialized)prepare(d);
    U basis[128]={};
    unsigned coords[128]={};
    vector<unsigned> syz;
    int bit=0;
    for(int f:q)for(int j=0;j<=d;j++){
        U z=0;
        unsigned r=1U<<(bit++);
        for(int x=f;x;x&=x-1) z^=cube[j][__builtin_ctz(x)];
        while(z){
            int a=(uint64_t)z ? __builtin_ctzll(z):64+__builtin_ctzll(z>>64);
            if(!basis[a]){basis[a]=z;coords[a]=r;break;}
            z^=basis[a];r^=coords[a];
        }
        if(!z) syz.push_back(r);
    }
    return syz;
}
u64 gaussian2(int t,int h){
    if(t<h)return 0;
    u64 c=1;
    for(int i=1;i<=h;i++) c=c*((1ULL<<(t-h+i))-1)/((1ULL<<i)-1);
    return c;
}
struct Lifts{
    int t,h,freebits;
    vector<vector<unsigned>> shear;
    u64 total=0,spaces=0;
    // RREF enumeration with descending pivots. A new basis element is
    // supported on its pivot and on nonpivot columns above it.
    void visit(int p,int left,int freecols,const Span& prev){
        if(!left){
            spaces++;
            assert(prev.rank<=freebits);
            total+=1ULL<<(freebits-prev.rank);
            return;
        }
        if(p<left)return;
        if(p>left) visit(p-1,left,freecols|(1<<(p-1)),prev);
        int pivot=1<<(p-1);
        // Current pivot is smaller than earlier free columns.
        for(int a=freecols;;a=(a-1)&freecols){
            Span next=prev;
            for(unsigned x:shear[pivot|a]) next.add(x);
            visit(p-1,left-1,freecols,next);
            if(!a)break;
        }
    }
    u64 count(int d,const vector<int>& q,const vector<unsigned>& syz,int m){
        h=m;t=syz.size();
        if(t<h)return 0;
        const int e=q.size(),D=d*(d+1)/2;
        freebits=h*(D-e);
        assert(t<=16 && d*e<32 && freebits<64);
        if(!freebits) return gaussian2(t,h);
        Span E;
        for(int f:q)E.add(f);
        assert(E.rank==e);
        shear.resize(1<<t);
        for(int i=0;i<t;i++){
            // Transpose of the lift change, from d*e to Q/E.
            vector<unsigned> rows(D);
            for(int j=0;j<e;j++){
                unsigned coeff=syz[i]>>((d+1)*j);
                for(int l=0;l<d;l++){
                    unsigned x=(coeff>>d&1)<<l;
                    for(int z=0;z<d;z++) if(coeff>>z&1) x^=1U<<mon[z][l];
                    for(x=E.project(x);x;x&=x-1)rows[__builtin_ctz(x)]^=1U<<(j*d+l);
                }
            }
            shear[1<<i]=rows;
        }
        for(int i=1;i<(1<<t);i++){
            if(i&(i-1)){
                auto &a=shear[i&(i-1)],&b=shear[i&-i];
                shear[i].resize(D);
                for(int j=0;j<D;j++)shear[i][j]=a[j]^b[j];
            }
        }
        for(auto& row:shear){
            Span b;
            for(auto x:row)b.add(x);
            row.clear();
            for(auto x:b.b)if(x)row.push_back(x);
        }
        visit(t,h,0,Span{});
        assert(spaces==gaussian2(t,h));
        return total;
    }
};
#ifndef PART_OF_CENSUS
int main(int argc,char**argv){
    ios::sync_with_stdio(false);
    assert(argc==2);
    string s;
    bool big=string(argv[1])=="512";
    while(getline(cin,s)){
        istringstream a(s);
        int id,n,d,t=-1,x;
        if(big){n=9;a>>id>>d>>t;}
        else a>>n>>id>>d;
        vector<int> q;
        while(a>>x)q.push_back(x);
        assert(d+(int)q.size()==n);
        if(d>7 || d==1)continue;
        auto syz=syzygies(d,q);
        if(big)assert(t==(int)syz.size());
        t=syz.size();
        if(t<2)continue;
        u64 aut=0;
#ifdef AUT
        aut=aut_order(d,q);
        assert(aut);
#endif
        for(int h=2;h<=min(t,11-n);h++){
            if(big&&h!=2)continue;
            Lifts L;
            u64 tot=L.count(d,q,syz,h);
            assert(tot>0);
            cout<<n+h<<' '<<d<<' '<<h<<' '<<id<<' '<<t<<' '<<tot<<' '<<aut<<'\n';
        }
    }
    return 0;
}
#endif

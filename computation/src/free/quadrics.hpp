#pragma once
#include <sstream>
#ifdef NDEBUG
#error Assertions required
#endif
#include <iostream>
#include <cstdint>
#include <vector>
#include <array>
#include <algorithm>
#include <string>
#include <cassert>
#include <map>
using namespace std;
using U=__uint128_t;
int mon[9][9],var[9][9][9];
U cube[10][45];
int initialized=0;
void prepare(int d){
    initialized=d;
    int a=0;
    for(int i=0;i<d;i++) for(int j=i;j<d;j++)for(int k=j;k<d;k++){
        int x[]={i,j,k};
        do {var[x[0]][x[1]][x[2]]=a;} while(next_permutation(x,x+3)); a++;
    }
    assert(a<=128);
    int m=0;
    auto put=[&](int i,int j){
        mon[i][j]=mon[j][i]=m;
        for(int k=0;k<d;k++) cube[k][m]=U(1)<<var[i][j][k];
        cube[d][m]=(U(1)<<var[i][i][j])^(U(1)<<var[i][j][j]);
        ++m;
    };
    for(int i=0;i<d;i++)put(i,i);
    for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)put(i,j);
}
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

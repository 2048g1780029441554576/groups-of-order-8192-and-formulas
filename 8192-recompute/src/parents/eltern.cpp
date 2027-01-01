// Decode the SmallGrp 1.5.4 order-512 presentations according to smlgp7.g.
// Determine the dimension of the space of admissible last-layer functionals.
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
int tab[256];
int mon[9][9],var[9][9][9];
U cube[10][45];
int ct[10][64],de[10],du[10];
int lo[]={0,0,0,2045,60904,420515,7532393,10493062,10494201};
int hi[]={0,0,0,2045,67612,6249623,10481221,10494173,10494212};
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
void process(int id,const array<int,120>& v){
    int d=3;
    while(d<=8&&hi[d]<id)d++;
    if(d>=8||lo[d]>id)return;
    if(d!=initialized)prepare(d);
    int q[10]={};
    int j=0;
    for(int n=1;n<9;n++)for(int k=0;k<n;k++)for(int l=k;l<n;l++,j++){
        if(v[j]){
            assert(n>=d && l<d && v[j]==1);
            q[n-d]|=1<<mon[k][l];
        }
    }
    U basis[128]={};
    int t=0;
    for(int i=0;i<9-d;i++)for(int k=0;k<=d;k++){
        U z=0;
        for(unsigned x=q[i];x;x&=x-1) z^=cube[k][__builtin_ctz(x)];
        while(z){
            int a=(uint64_t)z ? __builtin_ctzll(z):64+__builtin_ctzll(z>>64);
            if(!basis[a]){basis[a]=z;break;}
            z^=basis[a];
        }
        if(!z) t++;
    }
    ct[d][t]++;
    if(t>=2){
        cout<<id<<' '<<d<<' '<<t;
        for(int i=0;i<9-d;i++)cout<<' '<<q[i];
        cout<<'\n';
    }
}
template<class Visitor> int decode(Visitor visit){
    ios::sync_with_stdio(false);
    string alphabet="%&()*+,-./0123456789:<=>ABCDEFGHIJKLMNOPQRSTUVWXYZ[]^abcdefghijklmnopqrstuvwxyz{}";
    assert(alphabet.size()==81);
    int aa=0;
    for(char c:alphabet)tab[int(c)]=aa++;
    vector<string> strs,refs;
    string s;
    while(getline(cin,s)){
        int j=s.find(' ');
        (stoi(s.substr(0,j))==106?refs:strs).push_back(s.substr(j+1));
    }
    int id=0;
    for(auto& line:strs){
        int start=id;
        array<int,120> v;
        vector<int> free0;
        for(int i=0;i<30;i++){
            int t=tab[int(line[i])];
            for(int j=3;j>=0;j--){v[4*i+j]=t%3;t/=3;}
        }
        for(int i=0;i<120;i++) if(v[i]==2)free0.push_back(i);
        int h=(free0.size()+3)/4;
        for(int i=30;i<int(line.size());){
            char kind=line[i++];
            assert(kind==' '||kind=='!');
            int free1[6],n=0;
            for(int j=0;j<h;j++){
                int t=tab[int(line[i++])];
                for(int l=3;l>=0;l--){
                    if(4*j+l<int(free0.size()))v[free0[4*j+l]]=t%3;
                    t/=3;
                }
            }
            for(int a:free0)if(v[a]==2){assert(n<6);free1[n++]=a;}
            string word;
            if(kind=='!'){
                int ref=81*tab[int(line[i])]+tab[int(line[i+1])];
                word=refs.at(ref-1);i+=2;
            }else{
                int a=i; while(i<int(line.size())&&line[i]!=' '&&line[i]!='!')i++;
                word=line.substr(a,i-a);
            }
            for(char c:word){
                int b=tab[int(c)];
                for(int a=0;a<n;a++)v[free1[a]]=(b>>(5-a))&1;
                visit(++id,v);
            }
        }
        if(id-start!=1000 && id!=10494213){cerr<<id<<" "<<start<<" "<<line.substr(0,100)<<"\n";return 1;}
    }
    assert(id==10494213);
    for(int d=3;d<=8;d++)for(int t=0;t<64;t++)if(ct[d][t]) cerr<<d<<' '<<t<<' '<<ct[d][t]<<'\n';
    return 0;
}
int main(){return decode(process);}

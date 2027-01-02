#pragma once
#include "k3_formen.hpp"
struct Ring{
    int d,D=0,c=0;int x[36]{},y[36]{},mon[8][8]{},cube[8][8][8]{};
    u64 mask;
    explicit Ring(int n):d(n){
        auto put=[&](int i,int j){x[D]=i;y[D]=j;mon[i][j]=mon[j][i]=D++;};
        for(int i=0;i<d;i++)put(i,i);
        for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)put(i,j);
        mask=b2(D)-1;
        for(int i=0;i<d;i++)for(int j=i;j<d;j++)for(int k=j;k<d;k++){
            array<int,3> a{i,j,k};
            do{cube[a[0]][a[1]][a[2]]=c;}while(next_permutation(a.begin(),a.end()));
            c++;
        }
    }
    u64 xy(u32 a,u32 b)const{
        u64 z=0;EACH(i,a)EACH(j,b)z^=b2(mon[lo(i)][lo(j)]);return z;
    }
    vector<U> kernel(const Pencil& p)const{
        int r=p.r;assert(r*D<128&&p.a<=d);
        SpanK<U> s;
        for(int l=0;l<2;l++){
            U eq[120]{};
            for(int j=0;j<r;j++){
                u32 v=part(p.b[j],l);
                for(int i=0;i<D;i++){
                    U t=b3(j*D+i);
                    int a=x[i],b=y[i];
                    EACH(k,v&255)eq[cube[a][b][lo(k)]]^=t;
                    if(v&256){eq[cube[a][a][b]]^=t;eq[cube[a][b][b]]^=t;}
                }
            }
            for(int i=0;i<c;i++)s.add(eq[i]);
        }
        return s.kernel(r*D);
    }
    bool possible(const vector<U>& sol,int r)const{
        for(u32 j=1;j<b1(r);j++){
            bool ok=false;
            for(U q:sol){
                u64 v=0;EACH(a,j)v^=u64(q>>(lo(a)*D));
                if(v&mask){ok=true;break;}
            }
            if(!ok)return false;
        }
        return true;
    }
    bool inject(U z,int r)const{
        u64 v[6];int row[6];int n=0;
        for(int i=0;i<r;i++){
            u64 a=u64(z>>(i*D))&mask;
            for(int j=0;j<n;j++)if(a&b2(row[j]))a^=v[j];
            if(!a)return false;
            row[n]=lo(a);v[n++]=a;
        }
        return true;
    }
};

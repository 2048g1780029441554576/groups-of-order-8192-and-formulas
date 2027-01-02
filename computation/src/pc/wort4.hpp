#pragma once
#include <bits/stdc++.h>
namespace Wort {
#include "zentral.hpp"
#include "paare.hpp"
struct Frame{
    static Input source(const Base& b){
        return {b.d+b.e,0,b.d,vector<int>(b.E,b.E+b.e)};
    }
    Central pc;
    u32 r[5]{},top[4]{};
    optional<Automorphisms> au;
    Frame(const Layer& layer,int k,const u32* chi,const u32* alt):pc(source(layer.b)){
        const auto& b=layer.b;
        assert(b.h<=5&&k<=4);
        for(int i=0;i<b.h;i++)r[i]=app(b.syz,layer.Urow[i]);
        int nf=b.e*(b.e-1)/2;
        assert(nf+b.h*b.m<32);
        for(int i=0;i<k;i++){
            int idx=0;top[i]=chi[i]<<nf;
            for(int j=0;j<b.e;j++)for(int l=j+1;l<b.e;l++)
                if(alt[i]&bit(idx++))top[i]^=bit(l*(l-1)/2+j);
        }
        au.emplace(pc,r,top,b.h,k);
    }
    U count(const Act& a,Stats& st){
        Maps g{};
        copy_n(a.G.col,au->d,g.G);copy_n(a.H.col,au->e,g.H);
        copy_n(a.R.col,au->h,g.R);copy_n(a.Q4.col,au->k,g.Q);
        return au->evaluate(g,st);
    }
};
}

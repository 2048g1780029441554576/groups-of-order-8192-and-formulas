#include <bits/stdc++.h>
#include "modell.hpp"
struct K5;
struct Diag;
U simultan(K5&,const Diag&);
#define BRUECKE
#include "k5_main.cpp"
#undef LOOP
namespace Gegen {
#define main anbau_main
#include "anbau.cpp"
#undef main
}
// Nur der homogene Rahmen geht vom spezialisierten Suchprogramm in
// den simultanen Relations- und Automorphismenlöser über.
U simultan(K5& a,const Diag& g){
    static thread_local unique_ptr<Gegen::Engine> engine;
    if(!engine||engine->d!=a.d||engine->dim[2]!=a.e||engine->dim[3]!=a.h||engine->dim[4]!=a.k||engine->dim[5]!=a.l){
        Profile t{a.d,a.e,a.h,a.k,a.l,"-"};
        engine=make_unique<Gegen::Engine>(Gegen::Profile(t.name(),"-"),0);
    }
    auto& z=*engine;
    for(int r=2;r<=5;r++)for(auto [j,i]:z.R[r])
        for(int s=z.start[r];s<z.start[r+1];s++){
            auto x=a.rel[j][i][s];assert(!x||!~x);z.rel[j][i][s]=x;
        }
    Gegen::Map im{};
    const Matrix *m[6]={nullptr,&g.a->G,&g.a->H,&g.a->R,&g.a->Q4,&g.V};
    for(int r=1;r<=5;r++)for(int i=z.start[r];i<z.start[r+1];i++)
        im[i]=m[r]->col[i-z.start[r]]<<z.start[r];
    return z.anbau(im);
}

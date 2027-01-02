#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
namespace ext {
#include "ext.hpp"
}
#include "modell.hpp"
#define main anderes_main
#define ACHSE
#include "schnell.cpp"
#undef main
void work(string name,int step,int sample){
    Profile a(name,"-");int d=a.d,h=name[2]-'0';
    assert((h>=2||a.c>=5)&&a.e==2&&d<=8);
    double st=omp_get_wtime();clock_t before=clock();
    ifstream f("work/zwei"+to_string(d));
    ext::Int ans;int nr=0;double est=0;
    int b,dd,t,num;
    while(f>>dd>>b){
        u64 q[2];f>>q[0]>>q[1]>>t;
        for(int i=0,x;i<t;i++)f>>x;
        f>>num;vector<u64> gs(num);for(auto& x:gs)f>>x;
        assert(f&&dd==d);
        if(t<(h==1?3:h))continue;
        nr++;
        U mass=0;ext::Int ttl;
        ProfileRun stat;int z=0;
        for(u64 x:gs){
            auto v=ext::lower(d,b,x);
            for(auto& c:v)ext::plusEq(mass,c.weight);
            for(size_t i=0;i<v.size();i+=step){
                auto [g,weight]=v[i];
                Diag dg{};dg.id=g==ext::eye(d);dg.w=1;
                Engine m(a,sample);
                u64 G[36];int k=0;
                for(int j=0;j<d;j++)dg.g[j]=ext::col(g,d,j);
                u32 mon[8][8]{};
                for(int j=0;j<d;j++)mon[j][j]=k++;
                for(int j=0;j<d;j++)for(int l=j+1;l<d;l++)mon[j][l]=mon[l][j]=k++;
                U gt=ext::transpose(g,d);
                for(auto [j,l]:m.R[2]){
                    int idx=mon[j][l];
                    for(int e=0;e<2;e++)if(q[e]>>idx&1)m.rel[j][l][d+e]=~U(0);
                    G[idx]=0;
                    BITS(u,ext::col(gt,d,j))BITS(r,ext::col(gt,d,l))G[idx]^=one(mon[low(u)][low(u32(r))]);
                }
                for(int e=0;e<2;e++){
                    u64 y=app(G,q[e]);int l=1;
                    while(l<4&&app(q,l)!=y)l++;
                    assert(l<4);
                    BITS(r,l)dg.g[d+low(u32(r))]|=unit(d+e);
                }
                if(!z)assert(int(m.lines(3).size())==t);
                double t0=cpu();m.frame(3,{dg});est+=(cpu()-t0+m.stats.estimate)*step;
                ttl+=ext::Int(m.stats.total)*weight;stat.plus(m.stats);z++;
            }
        }
        assert(mass==ext::product(num,ext::blockOrder(d,b)));
        ext::Int res=step==1&&!sample?ext::divide(ttl,mass):0;ans+=res;
        cerr<<name<<" "<<q[0]<<" "<<q[1]<<" "<<z<<" "<<res<<" ";stat.show(cerr,a.c);cerr<<" "<<est<<endl;
    }
    assert(nr&&f.eof());
    cout<<name<<" "<<ans<<" "<<step<<" "<<sample<<" "<<est<<" "<<double(clock()-before)/CLOCKS_PER_SEC<<" "<<omp_get_wtime()-st<<endl;
}
int main(int argc,char**argv){
    assert(argc>=4);ext::readgl();
    for(int i=3;i<argc;i++)work(argv[i],stoi(argv[1]),stoi(argv[2]));
}

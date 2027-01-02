#include <bits/stdc++.h>
#include <cassert>
#include <omp.h>
namespace ext {
#include "ext.hpp"
}
#include "achtsys.hpp"
#ifdef WORT
using Act=K4System::ActionData;
struct Stats{int maxN=0,maxM=0,maxK=0,maxR=0;u64 work=0;};
#include "wort4.hpp"
#endif
void run(int d,int step){
    ifstream f("work/zwei"+to_string(d));
    int dd,b,t,n;ext::Int result;
    double start=omp_get_wtime();prepare(d);
    while(f>>dd>>b){
        int a,c;f>>a>>c>>t;assert(dd==d&&a>0&&c>0&&t>=2);
        for(int i=0,x;i<t;i++)f>>x;
        f>>n;vector<u64> gs(n);for(auto& x:gs)f>>x;
        Base B; B.init({d+2,0,d,{a,c}},2);assert(t==B.t&&t<=3);
        ext::Int total;U den=0;
        vector<Auto> elem;
        for(u64 x:gs){
            auto v=ext::lower(d,b,x);
            for(auto& c:v)ext::plusEq(den,c.weight);
            for(int j=0;j<int(v.size());j+=step){
                auto [g,w]=v[j];vector<int> mat;
                for(int i=0;i<d;i++)mat.push_back(ext::col(g,d,i));
                elem.push_back(B.make(mat,w));
            }
        }
        assert(den==ext::product(n,ext::blockOrder(d,b)));
        u64 work=0,calls=0;
        ext::rref<u32>(t,2,[&](u32* rows){
            Layer u(B,rows);
            auto upper=u.possible();int k=upper.size();assert(k<32);
            for(u32 j=1;j<unit(k);j++){
                u32 chi=0,alt=0;
                BITS(i,j){auto v=upper[loBit(i)];chi^=v.chi;alt^=v.alt;}
#ifdef WORT
                Wort::Frame sys(u,1,&chi,&alt);
                if(!sys.au->valid())continue;
#else
                K4System sys;
                sys.init(u,1,&chi,&alt);
                if(!sys.prepare())continue;
#endif
                for(auto& g:elem){
                    Lift l{};if(u.image(g,l,false)||u.imagePair(l,chi)!=chi)continue;
                    Matrix I{};I.col[0]=1;
                    K4System::ActionData h{g.identity,g.G,g.H,l.R,l.inv,I,I,{}};
                    copy_n(g.sym,B.D,h.sym);
#ifdef WORT
                    Stats st;U cnt=sys.count(h,st);calls++;
                    if(__builtin_add_overflow(work,st.work,&work))abort();
                    total+=ext::Int(cnt)*g.weight;
#else
                    EffResult z=eval_effective(sys,h);calls++;
                    if(__builtin_add_overflow(work,z.work,&work))abort();
                    total+=ext::Int(z.count)*g.weight;
#endif
                }
            }
        });
        if(step==1)result+=ext::divide(total,den);
        cerr<<d<<" "<<a<<" "<<c<<" "<<elem.size()<<" "<<calls<<" "<<work<<" "<<omp_get_wtime()-start<<endl;
    }
    assert(f.eof());cout<<d<<"221 "<<result<<" "<<step<<" "<<omp_get_wtime()-start<<endl;
}
int main(int argc,char**argv){
    ext::readgl();
    for(int i=2;i<argc;i++)run(atoi(argv[i]),atoi(argv[1]));
}

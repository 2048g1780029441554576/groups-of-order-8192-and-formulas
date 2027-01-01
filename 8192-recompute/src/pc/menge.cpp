#include "rang.hpp"
using namespace Alt;
int main(int argc,char**argv){
    int d=atoi(argv[1]),e=10-d,k=max(5,d),rmax=atoi(argv[2]);
    Points T(d);
    ifstream f("work/sp"+to_string(k)+to_string(11-k));
    w o;Plane p;
    struct Part{int ct=0;z raw=0,mass=0;};map<pair<int,int>,Part> H;
    while(f>>o>>p)if(p.r<=rmax&&p.r<=e&&p.b<=d){
        auto basis=T.kernel(p);Family F(p.r,T.D,basis);
        if(!F.nonempty())continue;
        F.setup();z c=F.count();auto& h=H[{p.r,int(basis.size())}];h.ct++;
        plusEq(h.raw,c);plusEq(h.mass,product(exact(product(6,frame(d,p.b)),o),product(c,gr(T.D-p.r,e-p.r))));
    }
    for(int i=2;i<=e;i++){
        z n=0,v=0;
        for(auto& [x,h]:H)if(x.first==i){
            cout<<i<<" "<<x.second<<" "<<h.ct<<" "<<str(h.raw)<<" "<<str(h.mass/(6*gl(d)))<<"\n";
            plusEq(n,h.raw);plusEq(v,h.mass);
        }
        cerr<<d<<" r="<<i<<" "<<str(n)<<" "<<str(v/(6*gl(d)))<<" "<<str(v)<<endl;
    }
}

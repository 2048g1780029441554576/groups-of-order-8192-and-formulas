#define Pair PairAlt
#define Auto AutoAlt
#include "rang.hpp"
#undef Auto
#undef Pair
#include "achsenbasis.hpp"
using namespace Alt;
struct All:Store{
    int xy(int i,int j){return 1<<mon[i][j];}
#include "inc4.hpp"
    void go(int D,int step){
        d=D;e=4;prepare(d);
        double st=omp_get_wtime();
        int id,t,o,dd;u64 ord;
        ifstream f("work/E"+to_string(d)+"3");assert(f);
        while(f>>id>>dd>>t>>ord){
            List q(3);for(auto& x:q)f>>x;
            assert(f&&dd==d&&t>=2);
            if(id%step==0||id==1)extend(q);
            if(id%100==0)cerr<<"Ergänzt "<<id<<" "<<attempts<<" "<<data.size()<<" "<<omp_get_wtime()-st<<endl;
        }
        assert(f.eof());
        int k=max(5,d);Points T(d);z expect=0;Plane p;
        ifstream file("work/sp"+to_string(k)+to_string(11-k));w n;int nr=0;
        while(file>>n>>p)if(p.r<=4&&p.b<=d){
            auto basis=T.kernel(p);Family F(p.r,T.D,basis);
            if(!F.nonempty())continue;
            F.setup();z c=F.count();assert(c);
            plusEq(expect,product(exact(product(6,frame(d,p.b)),n),product(c,gr(T.D-p.r,4-p.r))));
            if(p.r==4&&(!(++nr%step)||nr==1))direct(T,p,basis,c);
        }
        assert(file.eof());cerr<<"Inzidenz "<<nr<<" "<<attempts<<" "<<data.size()<<" "<<omp_get_wtime()-st<<endl;
        int i=0;z mass=0;map<int,int> hist;int extra=0;
        for(auto& q:data){
            List v(q.q,q.q+4);
            int t=syzygies(d,v).size();assert(t>=2);
            u64 o=aut_order(d,v);plusEq(mass,product(exact(::gl(d),o),frame(t,2)));
            hist[t]++;extra+=o>192;
            cout<<++i<<" "<<d<<" "<<t<<" "<<o;
            for(int x:v)cout<<" "<<x;
            cout<<"\n";
        }
        cerr<<"Masse "<<str(mass)<<" "<<str(expect)<<" "<<extra<<" "<<omp_get_wtime()-st;
        for(auto [t,n]:hist)cerr<<" "<<t<<"/"<<n;
        cerr<<endl;assert(mass<=expect&&(step>1||mass==expect));
    }
};
int main(int argc,char**argv){
    All a{};a.go(atoi(argv[1]),atoi(argv[2]));
}

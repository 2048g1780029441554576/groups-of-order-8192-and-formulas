#define Auto AutoAlt
#define Pair PairAlt
#include "rang.hpp"
#undef Auto
#undef Pair
#include "achsenbasis.hpp"
#include "affin.hpp"
using namespace Alt;
#include "sammle.hpp"
struct Fuenf {
    Unique uniques;
    int d=5,e=5;
    u64 total=0,big=0,k4=0;
    u32 tr[32768]{};
    Fuenf(){
        prepare(5);Points T(5);
        for(int i=1;i<32768;i++){
            int b=loBit(u32(i));u x=T.v[b];
            int a=loBit(x),c=x&(x-1);u y=unit(mon[a][a]);
            if(c)y=unit(mon[a][loBit(u(c))]);
            else for(int j=0;j<5;j++)if(j!=a)y^=unit(mon[a][j]);
            tr[i]=tr[i&(i-1)]^y;
        }
    }
    void submit(const List& q){
        total++;
        uniques.add(q);
    }
    void direct(const Points& T,const Plane& p,const vector<z>& basis,z cnt){
        int n=basis.size(),r=p.r;
        assert(e==r&&n<=34);
        Piv<z> K;
        for(int i=0;i<n;i++)K.add(basis[i],z(1)<<i);
        AffOr::Gen group(n);
        auto move=[&](w g,w a){
            Image im(T,g);
            AffOr::Mat rho;
            bool id=true;
            int jj=0;for(z x:basis){
                z v=0;
                for(int j=0;j<r;j++){
                    w y=applyCols(im.actD,T.part(x,j));
                    for(u m=col(a,r,j);m;m&=m-1)v^=z(y)<<(T.D*bit0(m));
                }
                w b=K.coords(v);rho.col[jj]=b;id&=b==one(jj);jj++;
            }
            if(!id)group.put(rho);
        };
        for(int i=p.b;i<d;i++)for(int j=0;j<d;j++)if(i!=j)move(eye(d)^(w(1)<<(i+j*d)),eye(r));
        for(auto h:p.chain().second){
            w g=eye(d);
            for(int i=0;i<p.b;i++)g^=w((1u<<i)^col(transpose(h.P,p.b),p.b,i))<<(i*d);
            move(g,h.A);
        }
        AffOr::Fiber fib{};
        copy(basis.begin(),basis.end(),fib.c);
        Family family(r,T.D,basis);z count=0,all=0;
        List q(5);
        auto emit=[&](z x,w weight){
            all+=weight;
            if(!family.full(x))return;
            count+=weight;
            for(int j=0;j<5;j++)q[j]=tr[T.part(x,j)];
            submit(q);
        };
        AffOr::rec(fib,n,group.gens,1,emit);
        assert(all==one(n)&&count==cnt);
    }
    void go(int step,int start,int stop){
        Points T(d);
        ifstream file("work/sp56");w ord;Plane p;
        int n=0,id=0;
        double st=omp_get_wtime();
        while(file>>ord>>p){
            if(p.r!=5)continue;
            n++;
            if(n<start||n>stop||(n-start)%step)continue;
            auto basis=T.kernel(p);Family F(p.r,T.D,basis);
            if(!F.nonempty())continue;
            F.setup();z c=F.count();assert(c);
            auto before=omp_get_wtime();direct(T,p,basis,c);id++;
            if(omp_get_wtime()-before>1||id%250==0)cerr<<n<<" "<<basis.size()<<" "<<total<<" "<<big<<" "<<k4<<" "<<omp_get_wtime()-st<<endl;
        }
        assert(file.eof());cerr<<"Ende "<<n<<" "<<id<<" "<<total<<" "<<big<<" "<<k4<<" "<<omp_get_wtime()-st<<endl;
    }
};
int main(int argc,char** argv){
    Fuenf a;a.go(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]));a.uniques.dump();
}

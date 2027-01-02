#define STROM
#ifdef DREI
#define main nichtmain
#include "drei.cpp"
#undef main
#else
#include "modell.hpp"
#define main nichtmain
#include "vier.cpp"
#undef main
#endif
#include "pack.hpp"
Pack packed;
#if defined(FLAGGEN) && !defined(DREI)
#include "flaggen.hpp"
#endif
struct Run{
    string input,name;
    int d,e,N,step;
    double start;
    u64 calls=0;
    U total=0;
    explicit Run(string a,int st):input(a),d(a[0]-'0'),e(a[1]-'0'),N(0),step(st),start(omp_get_wtime()){
#ifdef DREI
        name=a+"3";
#else
        name=a+"21";
        prepare(d);
#endif
    }
    void go(){
        string base="work/";
        bool bin=input=="55",test=getenv("PROBE55")!=nullptr;
        string source=test?"pv55":"E"+input;
        ifstream f(base+source+(bin?".bin":"")),k(base+"G"+(test?"pv55":input)+"_0");assert(f&&k);
        ifstream large(base+source+".big");
        string prefix=base+(getenv("PRUEF")?getenv("PRUEF"):"strom")+name;
        int tmin=getenv("TMIN")?atoi(getenv("TMIN")):0;
        int tmax=getenv("TMAX")?atoi(getenv("TMAX")):16;
        if(test||tmin||tmax<16)assert(step>1);
        int skip=0;
        ofstream log;
        if(step==1){
            ifstream file(prefix+".log");
            int left,right;string s;
            while(file>>left>>right>>s){assert(left==skip+1&&right>=left);skip=right;U x=parse(s);assert(!__builtin_add_overflow(total,x,&total));}
            assert(file.eof()||!file.is_open());
            log.open(prefix+".log",ios::app);
        }
        int id,t,nd;u64 n;
        vector<Parent> ps;int done=0;
        auto consume=[&](){
            vector<U> r(ps.size());
            #pragma omp parallel for schedule(dynamic,8)
            for(size_t i=0;i<ps.size();i++){
                auto& p=ps[i];
#ifdef DREI
                auto out=solve(p,3);r[i]=out.z/out.o;
#else
#ifdef FLAGGEN
                u64 o0=ord.at({10,p.id});
                // In dimension six the flag stabilizer may contain millions
                // of elements. Evaluate its contribution via classes below.
                if(p.d==5 && flags(p,o0)){r[i]=planes(p,o0);continue;}
#endif
                Task task;task.init(p,2,1);
                u64 num=gaussian(p.t,2);
                subspaces(p.t,2,0,num,1,[&](auto v){task.visit(v);});
                auto& o=task.st;
                assert(num==o.count&&o.order==ord.at({10,p.id})&&o.sum%o.order==0);r[i]=o.sum/o.order;
#endif
            }
            U sub=0;
            for(U x:r)assert(!__builtin_add_overflow(sub,x,&sub));
            assert(!__builtin_add_overflow(total,sub,&total));
            calls+=ps.size();ps.clear();ord.clear();table.clear();
            if(step==1&&N>skip){log<<done+1<<" "<<N<<" "<<decimal(sub)<<endl;assert(log);}
            if(!(N%2097152))cerr<<N<<" "<<calls<<" "<<omp_get_wtime()-start<<endl;
            done=N;
        };
        u64 code=0;
        while(true){
            if(bin){
                if(!f.read((char*)&code,8))break;
                id=N+1;nd=d;t=(code>>52)&15;n=code>>56;
                if(n==255){
                    u64 x;large.read((char*)&x,8);assert(large&&(x>>32)==u64(id));
                    n=u32(x);assert(n>192);
                }
            }else if(!(f>>id>>nd>>t>>n))break;
            assert(id==++N&&nd==d&&t>=2&&n>0);
            Parent p;p.d=nd;p.t=t;p.order=10;p.id=id;
            if(!bin){p.q.resize(e);for(auto& x:p.q)f>>x;}
            assert(f);
            Key key{10,id};
            if(n>192){
                int order,idx,h,z;u64 o;k>>order>>idx>>h>>o>>z;assert(k&&order==d+e&&idx==id&&h==d&&o==n&&z>0);
                auto& v=table[key];u64 mass=0;
                for(int j=0;j<z;j++){
                    u64 w;k>>w;vector<int> g(d);for(auto& x:g)k>>x;
                    assert(k&&w>0&&w<=n-mass);mass+=w;v.emplace_back(w,g);
                }
                assert(mass==n);
            }
#ifdef DREI
            bool use=t>=3;
#else
            bool use=true;
#endif
            if(use&&t>=tmin&&t<=tmax&&id>skip&&(id%step==0||id==1||((tmin||tmax<16)&&step==2))){
                if(bin)packed.decode(code,p.q);
                ord[key]=n;
                ps.push_back(move(p));
            }
            if(!(id%8192))consume();
        }
        if(N>done)consume();
        if(bin)assert(f.gcount()==0&&!large.read((char*)&code,8)&&large.eof()&&large.gcount()==0);
        int dummy;assert(f.eof()&&N>0&&skip<=N&&!(k>>dummy)&&k.eof());
        ostringstream s;s<<name<<" "<<decimal(total)<<" "<<step<<" "<<N<<" "<<calls<<" "<<omp_get_wtime()-start<<endl;
        if(step==1){ofstream out(prefix+".txt");out<<s.str();out.close();assert(out);}
        cout<<s.str()<<flush;
    }
};
#ifndef PROBELAUF
int main(int argc,char**argv){
#ifdef DREI
    read_modules();
    for(int h=1;h<=4;h++)classes[h]=glclasses(h);
#endif
    for(int i=2;i<argc;i++)Run(argv[i],atoi(argv[1])).go();
}
#endif

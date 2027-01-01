#include "k3_joint.hpp"
#include "k3_glvoll.inc"
struct Entry{int d,e;string ref;string name()const{return to_string(d)+to_string(e)+"2";}};
struct Summary{U num=0,ord=0;u64 moves=0,fixed=0;int maxn=0;double spent=0;};
Summary solve(const Entry& a,const Ring& b,const Pencil& p){
    double t0=cpu();Summary z{};
    z.ord=U(p.order)*gl(a.d-p.a)*b2(p.a*(a.d-p.a));
    auto v=b.kernel(p);
    if(b.possible(v,p.r)){
        auto cls=fastClasses(p);
        expand(p,a.d,cls,[&](auto& g,auto& P,int op,U mult){
            z.moves++;SystemK s(b,p,g);
            auto sol=s.fixed(v,P);
            if(!b.possible(sol,p.r))return;
            z.fixed++;z.maxn=max(z.maxn,int(sol.size()));
            Extra ex(s,op);
            Offset f(s,g,P,op);
            U w=ex.count(a.e-p.r,sol,f);
            inc(z.num,w,mult);
        });
    }
    if(z.num%z.ord){cerr<<a.name()<<" r "<<p.r<<" "<<decimal(z.num)<<" / "<<decimal(z.ord)<<endl;abort();}
    z.spent=cpu()-t0;return z;
}
void run(const Entry& a,const string& prefix,int sample){
    auto start=omp_get_wtime();clock_t before=clock();
    Ring b(a.d);vector<Pencil> ps;
    for(int r=2;r<=a.e;r++)for(auto& p:readK(r))if(p.a<=a.d)ps.push_back(p);
    int n=ps.size();assert(n>0&&a.e<=6);
    if(sample){
        map<pair<int,int>,vector<int>> gr;
        for(int i=0;i<n;i++){
            auto& p=ps[i];auto v=b.kernel(p);if(!b.possible(v,p.r))continue;
            gr[{p.r,int(v.size())/4}].push_back(i);
        }
        mt19937 gen(731);double est=0;
        for(auto& [key,w]:gr){
            shuffle(w.begin(),w.end(),gen);
            double a0=cpu();int r=min<int>(sample,w.size());
            u64 num=0;
            for(int i=0;i<r;i++){auto x=solve(a,b,ps[w[i]]);num+=x.moves;}
            double t1=cpu()-a0;
            est+=t1*w.size()/r;
            cout<<a.name()<<" Probe "<<key.first<<" "<<key.second<<" "<<w.size()<<" "<<r<<" "<<num<<" "<<t1<<" "<<t1*w.size()/r<<" "<<mem()<<endl;
        }
        cout<<a.name()<<" Prognose "<<n<<" "<<(clock()-before)/double(CLOCKS_PER_SEC)<<" "<<est<<" "<<mem()<<endl;return;
    }
    assert(prefix.starts_with("k3_"));string path="work/"+prefix+a.name();
    vector<Summary> stats(n);
    ifstream in(path+".log");string line;uintmax_t len=0;
    while(getline(in,line)){
        if(in.eof()){filesystem::resize_file(path+".log",len);break;}
        len+=line.size()+1;
        istringstream f(line);int i,r;string val,o;
        f>>i>>r;assert(f&&i>=0&&i<n&&ps[i].r==r&&!stats[i].ord);
        auto& z=stats[i];f>>o>>val>>z.moves>>z.fixed>>z.maxn>>z.spent;assert(f);
        z.num=parse(val);z.ord=parse(o);assert(z.ord&&z.num%z.ord==0);
    }
    ofstream log(path+".log",ios::app);assert(log);
    vector<int> order(n);iota(order.begin(),order.end(),0);
    mt19937 gen(61);shuffle(order.begin(),order.end(),gen);
    #pragma omp parallel for schedule(dynamic,1)
    for(int j=0;j<n;j++){
        int i=order[j];if(stats[i].ord)continue;
        auto& z=stats[i];z=solve(a,b,ps[i]);
        #pragma omp critical
        {log<<i<<" "<<ps[i].r<<" "<<decimal(z.ord)<<" "<<decimal(z.num)<<" "<<z.moves<<" "<<z.fixed<<" "<<z.maxn<<" "<<z.spent<<endl;assert(log);}
    }
    log.close();assert(log);
    U ans=0,by[7]{};u64 moves=0,fix=0;
    for(int i=0;i<n;i++){
        auto& x=stats[i];assert(x.ord&&x.num%x.ord==0);inc(ans,x.num/x.ord);
        inc(by[ps[i].r],x.num/x.ord);moves+=x.moves;fix+=x.fixed;
    }
    ostringstream s;
    s<<a.name()<<" "<<decimal(ans)<<" "<<a.ref<<" "<<n<<" "<<moves<<" "<<fix<<" "<<fixed<<setprecision(5)<<(clock()-before)/double(CLOCKS_PER_SEC)<<" "<<omp_get_wtime()-start<<" "<<mem();
    for(int i=2;i<=a.e;i++)s<<" "<<decimal(by[i]);
    s<<endl;
    cout<<s.str()<<flush;if(a.ref!="-")assert(parse(a.ref)==ans);
    ofstream f(path+".txt");f<<s.str();f.close();assert(f);
}
int main(int argc,char** argv){
    assert(argc>=3);getSpare();
    for(int r=2;r<=6;r++)sieve[r].init(r);
    string sel=argv[2];
    ifstream f("work/pair_plan");Entry a;int h;
    while(f>>a.d>>a.e>>h>>a.ref)if(h==2&&(sel=="all"||(sel=="eich"&&a.ref!="-")||(sel=="ziel"&&a.ref=="-")||sel.find(a.name())!=string::npos))
        run(a,argv[1],argc>3?stoi(argv[3]):0);
}

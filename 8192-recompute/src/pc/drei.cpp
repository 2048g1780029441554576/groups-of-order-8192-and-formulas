#include "../core/graph.hpp"
#define K3NEU
#include "erganz.hpp"
struct Row{u64 o=0,n=0;U z=0;};
Row solve(const Parent& p,int h){
    Data b(p);Row out;
    auto visit=[&](const vector<int>& g,u64 w){
        Action a(b,h,g);U v=a.solve();
        if(getenv("QUER") && b.t>=2 && b.d*b.e<=16 && b.t<=8 && gaussian(b.t,h)<200000 && b.f<=10) assert(v==a.sockel());
        inc(out.z,v,w);
        out.o+=w;out.n++;
    };
    Key key={p.order,p.id};
#ifdef STROM
    if(ord.at(key)==1){
        vector<int> g;for(int i=0;i<p.d;i++)g.push_back(1<<i);
        visit(g,1);
    }else
#endif
    if(table.count(key)){for(auto& [w,g]:table.at(key))visit(g,w);}
    else for(auto& g:aut_matrices(p.d,p.q,false))visit(g,1);
    assert(out.o==(p.order>9?ord.at(key):aut_order(p.d,p.q))&&out.z%out.o==0);
    return out;
}
void run(const Profile& a,string pr,int sample){
    auto start=omp_get_wtime();clock_t before=clock();
    vector<const Parent*> ps;
    for(auto& p:lists.at({a.d,a.e}))if(p.t>=a.h)ps.push_back(&p);
    int n=ps.size();assert(n>0 || (a.d==3&&a.e==3&&a.h==7));
    if(sample){
        map<int,vector<const Parent*>> gr;
        for(auto p:ps)gr[p->t].push_back(p);
        mt19937 gen(731);double est=0;
        for(auto& [t,w]:gr){
            shuffle(w.begin(),w.end(),gen);
            double a0=cpu();int r=min<int>(sample,w.size());
            for(int i=0;i<r;i++)solve(*w[i],a.h);
            est+=(cpu()-a0)*w.size()/r;
        }
        cout<<a.name()<<" Probe "<<n<<" "<<(clock()-before)/double(CLOCKS_PER_SEC)<<" "<<est<<" "<<mem()<<endl;return;
    }
    assert(pr.starts_with("k3_"));
    string path="work/"+pr+a.name();
    vector<Row> r(n);
    ifstream in(path+".log");string line;uintmax_t len=0;
    while(getline(in,line)){
        if(in.eof()){filesystem::resize_file(path+".log",len);break;}
        len+=line.size()+1;
        istringstream f(line);int i,id;string val;
        f>>i>>id;assert(f&&i>=0&&i<n&&ps[i]->id==id&&!r[i].o);
        f>>r[i].o>>r[i].n>>val;assert(f&&r[i].o&&r[i].n);
        r[i].z=parse(val);assert(r[i].z%r[i].o==0);
    }
    ofstream log(path+".log",ios::app);assert(log);
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<n;i++)if(!r[i].o){
        auto p=ps[i];r[i]=solve(*p,a.h);
        #pragma omp critical
        {log<<i<<" "<<p->id<<" "<<r[i].o<<" "<<r[i].n<<" "<<decimal(r[i].z)<<"\n";assert(log);}
    }
    log.close();assert(log);U ans=0;u64 ng=0;
    for(auto x:r){assert(x.o&&x.z%x.o==0);inc(ans,x.z/x.o);ng+=x.n;}
    ostringstream s;
    s<<a.name()<<" "<<decimal(ans)<<" "<<a.ref<<" "<<n<<" "<<ng<<" "<<fixed<<setprecision(5)<<(clock()-before)/double(CLOCKS_PER_SEC)<<" "<<omp_get_wtime()-start<<" "<<mem()<<endl;
    cout<<s.str()<<flush;if(a.ref!="-")assert(parse(a.ref)==ans);
    ofstream f(path+".txt");f<<s.str();f.close();assert(f);
}
int main(int argc,char** argv){
    assert(argc>=3);read_data(); read_modules(); more(); if(getenv("ELTERN")){string s=getenv("ELTERN");plan.clear(); plan.push_back({s[0]-48,s[1]-48,3,"-"});}
    for(int h=1;h<=4;h++)classes[h]=glclasses(h);
    string sel=argv[2];
    for(auto& a:plan)if((getenv("ELTERN")?a.d+a.e>9:a.d+a.e<=9)&&(sel=="all"||(sel=="eich"&&a.ref!="-")||(sel=="ziel"&&a.ref=="-")||sel.find(a.name())!=string::npos))
        run(a,argv[1],argc>3?stoi(argv[3]):0);
    return 0;
}

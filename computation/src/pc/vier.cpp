#include "liste.hpp"
#include <set>
#include <unordered_map>
namespace fs=std::filesystem;
#ifndef GEGEN
using Act=K4System::ActionData;
#endif
string decimal(U v){
    if(!v)return "0";
    string s;
    while(v){s.push_back(char('0'+v%10));v/=10;}
    reverse(s.begin(),s.end());return s;
}
U parse(const string& s){
    U a=0;
    for(char c:s){
        assert(c>='0'&&c<='9'&&a<=(~U(0)-(c-'0'))/10);
        a=10*a+c-'0';
    }
    return a;
}
void increment(U& s,U x,u64 w=1){
    U z; assert(!__builtin_mul_overflow(x,U(w),&z));
    assert(!__builtin_add_overflow(s,z,&s));
}
#ifndef GEGEN
// Eine reduzierte Matrix je Unterraum. Für jede Pivotmenge stehen
// aufeinanderfolgende Binärzahlen für die freien Einträge.
template<class Callback> inline void subspaces(int t,int h,u64 start,u64 end,u64 stride,Callback visit){
    assert(t<32&&h<=6&&stride);
    u32 row[6],pivot[6],mask[6];int shift[6];
    u64 offset=0,next=start;
    for(u32 p=unit(h)-1;p<unit(t)&&next<end;){
        int i=0,bits=0;
        BITS(a,p){
            pivot[i]=a&-a;mask[i]=(unit(t)-2*pivot[i])&~p;
            shift[i]=bits;bits+=__builtin_popcount(mask[i]);i++;
        }
        assert(i==h&&bits<63);
        u64 stop=offset+one(bits);
        for(;next<min(stop,end);next+=stride){
            u64 z=next-offset;
            for(i=0;i<h;i++)row[i]=pivot[i]|_pdep_u32(z>>shift[i],mask[i]);
            visit(row);
        }
        offset=stop;
        u32 u=p&-p,v=p+u;
        p=v|(((p^v)>>2)>>loBit(u));
    }
    assert(next>=end);
}
#endif
struct Stats{
    U sum=0;
    u64 count=0,lower=0,upper=0,admit=0,fix=0,work=0,order=0;
    int maxN=0,maxM=0,maxR=0,maxK=0;
    void add(const Stats& b){
        count+=b.count;lower+=b.lower;upper+=b.upper;admit+=b.admit;fix+=b.fix;
        assert(!__builtin_add_overflow(work,b.work,&work));
        maxN=max(maxN,b.maxN);maxM=max(maxM,b.maxM);maxR=max(maxR,b.maxR);maxK=max(maxK,b.maxK);
    }
    void output(ostream& o)const{
        o<<count<<" "<<lower<<" "<<upper<<" "<<admit<<" "<<fix<<" "<<work
            <<" "<<maxN<<" "<<maxM<<" "<<maxR<<" "<<maxK;
    }
};
#ifdef GEGEN
#include "auto.hpp"
#else
#ifdef WORT
#include "wort4.hpp"
#endif
#include "compress.hpp"
#include "couplings.hpp"
struct Task{
#ifdef STROM
    static constexpr bool streaming=true;
#else
    static constexpr bool streaming=false;
#endif
    Couplings columns;
    Base b{};vector<Auto> elem;bool full;
    int k; Stats st;
    vector<Lift> ls;
    vector<Act> stabilizer;
    vector<u64> weights;
    void init(const Parent& in,int h,int last){
        b.init(in,h);k=last;
        Key key={in.order,in.id};
        auto it=table.find(key);
        full=it==table.end()||ord.at(key)<=192||(!streaming&&in.t>=7&&ord.at(key)<=1536);
#ifdef STROM
        if(ord.at(key)==1){
            vector<int> g;for(int i=0;i<b.d;i++)g.push_back(unit(i));
            elem.push_back(b.make(g,1));st.order=1;return;
        }
#endif
        if(full){
            auto gs=aut_matrices(b.d,in.q,false);
            elem.reserve(gs.size());
            for(auto& g:gs)elem.push_back(b.make(g,1));
            st.order=elem.size();
        }else{
            for(auto& [w,g]:it->second){
                elem.push_back(b.make(g,w));st.order+=w;
            }
        }
#ifdef STROM
        assert(st.order && st.order==ord.at(key));
#else
        assert(st.order && st.order==aut_order(b.d,in.q));
#endif
        assert(count_if(elem.begin(),elem.end(),[](auto& g){return g.identity&&g.weight==1;})==1);
        assert(elem.size()<=20160);if(in.order==10&&b.d==4&&getenv("WEIT"))full=true;
    }
    // Vergleich in Koordinaten der oberen Kernbasis. Nur falls die gesamte
    // Gruppe verfügbar ist, wird die Bahn durch ein Minimum vertreten.
    bool get_stab(const Layer& u,const Piv<u32>& coordinates,const u32* row,const u32* chi){
        stabilizer.clear();weights.clear();
        Piv<u32> sub;
        for(int i=0;i<k;i++)sub.add(chi[i],unit(i));
        assert(sub.rank==k);
        for(auto& g:ls){
            Matrix Q{};u32 images[4]={};bool stable=true;
            for(int i=0;i<k;i++){
                u32 y=images[i]=u.imagePair(g,chi[i]),z=sub.project(y);
                if(y){stable=false;if(!full)break;}
                BITS(s,z)Q.col[loBit(s)]|=unit(i);
            }
            if(!stable){
                if(!full)continue;
                for(int i=0;i<k;i++)images[i]=coordinates.coords(images[i]);
                for(int i=0;i<k;i++){
                    int j=i;
                    for(int l=i+1;l<k;l++)if(loBit(images[l])<loBit(images[j]))j=l;
                    swap(images[i],images[j]);u32 pivot=images[i]&-images[i];
                    for(int l=0;l<k;l++)if(l!=i&&(images[l]&pivot))images[l]^=images[i];
                }
                if(lexicographical_compare(images,images+k,row,row+k))return false;
                continue;
            }
            Act act{g.a->identity,g.a->G,g.a->H,g.R,g.inv,Q,Q.inverse(k),{}};
            copy_n(g.a->sym,b.D,act.sym);
            stabilizer.push_back(act);weights.push_back(g.a->weight);
        }
        assert(!stabilizer.empty());
        return true;
    }
#ifdef KONJ
#include "konjugiert.hpp"
#endif
    void visit(const u32* r){
        st.count++;
        Layer u(b,r);ls.clear();
        for(const auto& g:elem){
            Lift f{};
            int a=u.image(g,f,full);
            if(a<0)return;
            if(!a)ls.push_back(f);
        }
        st.lower++;
        auto upper=streaming?u.possible():columns.possible(u);int t=upper.size();
        st.maxK=max(st.maxK,t);
        if(t<k)return;
        Piv<u32> coordinates;assert(t<32);
        for(int i=0;i<t;i++)coordinates.add(upper[i].chi,unit(i));
        assert(coordinates.rank==t);
        subspaces(t,k,0,gaussian(t,k),1,[&](const u32* row){
            u32 chi[4]={},alt[4]={};
            for(int i=0;i<k;i++)BITS(a,row[i]){
                auto v=upper[loBit(a)];chi[i]^=v.chi;alt[i]^=v.alt;
            }
            if(!get_stab(u,coordinates,row,chi))return;
            st.upper++;
#ifdef WORT
            Wort::Frame sys(u,k,chi,alt);
            if(!sys.au->valid())return;
#else
            K4System sys;
            sys.init(u,k,chi,alt);
            if(!sys.prepare())return;
#endif
            st.admit++;U total=0;
#ifdef KONJ
            klassen();
#endif
            for(size_t i=0;i<stabilizer.size();i++){
                if(!weights[i])continue;
#ifdef WORT
                increment(total,sys.count(stabilizer[i],st),weights[i]);st.fix++;
#else
                EffResult z=eval_effective(sys,stabilizer[i]);st.fix++;
                increment(total,z.count,weights[i]);
                assert(!__builtin_add_overflow(st.work,z.work,&st.work));
                st.maxN=max(st.maxN,z.n_raw);st.maxR=max(st.maxR,z.r_raw);
                st.maxM=max(st.maxM,z.m_raw);
#endif
            }
            if(full){
                u64 o=stabilizer.size();assert(st.order%o==0&&total%o==0);
                assert(!__builtin_mul_overflow(total/o,U(st.order),&total));
            }
            increment(st.sum,total);
        });
    }
};
#endif
double cpu(){
    timespec t{};assert(!clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t));
    return t.tv_sec+1e-9*t.tv_nsec;
}
constexpr u64 step=4096;
// Für die Vorabschätzung jedes Stratum dim T getrennt beproben. Bei wenigen
// Unterräumen mindestens einen, höchstens die Hälfte auswählen.
void pilot(const Profile& a,int goal){
    prepare(a.d);
    map<int,vector<Slice>> grp;
    for(auto& s:slices(a,step))grp[s.in->t].push_back(s);
    Stats all;u64 size=0;double spent=0,forecast=0;
    mt19937_64 rng(4069);
    for(auto& [t,v]:grp){
        u64 n=0;for(auto& s:v)n+=s.end-s.start;
        u64 take=max<u64>(1,min<u64>(goal,n/2));
        u64 stride=max<u64>(1,(n+take-1)/take),idx=rng()%stride;
        double init=0,run=0;u64 calls=0;
        Stats stats;
        for(auto& s:v){
            u64 len=s.end-s.start;
            if(idx<len){
                double t0=cpu();
                Task task;task.init(*s.in,a.h,a.k);
                double t1=cpu();init+=t1-t0;calls++;
                subspaces(t,a.h,s.start+idx,s.end,stride,[&](auto r){task.visit(r);});
                run+=cpu()-t1;stats.add(task.st);
                idx+=stride*task.st.count;
            }
            assert(idx>=len);idx-=len;
        }
        assert(stats.count&&calls);
        all.add(stats);size+=n;spent+=init+run;
        forecast+=init*v.size()/calls+run*n/stats.count;
    }
    cout<<a.name()<<" "<<size<<" ";all.output(cout);
    cout<<" "<<fixed<<setprecision(6)<<spent<<" "<<forecast<<" "<<0<<endl;
}
void solve(Profile a,const string& prefix);
int main(int argc,char**argv){
    assert(argc>=3);read_data();
    string order=argv[2];
    if(order!="all")sort(plan.begin(),plan.end(),[&](auto& a,auto& b){return order.find(a.name())<order.find(b.name());});
    for(auto& a:plan){
        if(string(argv[2])!="all"&&string(argv[2]).find(a.name())==string::npos)continue;
        if(string(argv[1])=="pilot")pilot(a,stoi(argv[3]));
        else solve(a,argv[1]);
    }
    return 0;
}
#ifndef COMPLETE
void solve(Profile,const string&){abort();}
#endif
#ifdef COMPLETE
// Checkpoint je Stück. Unvollständige letzte Zeile beim Wiederanlauf
// verwerfen. Vor der Division werden alle Teile einer Elternkennung vereint.
void solve(Profile a,const string& prefix){
    prepare(a.d);
    auto jobs=slices(a,step);int z=jobs.size();
    string path="work/"+prefix+a.name();
    auto begin=omp_get_wtime();clock_t before=clock();
    vector<Stats> results(z);vector<char> done(z);
    ifstream in(path+".log");string line;
    uintmax_t len=0;
    while(getline(in,line)){
        if(in.eof()){fs::resize_file(path+".log",len);break;}
        len+=line.size()+1;
        istringstream f(line);int i,id;u64 start,end;string data;
        f>>i>>id>>start>>end;
        assert(f&&i>=0&&i<z&&!done[i]&&jobs[i].in->id==id&&jobs[i].start==start&&jobs[i].end==end);
        auto& r=results[i];
        f>>r.order>>data>>r.count>>r.lower>>r.upper>>r.admit>>r.fix>>r.work>>r.maxN>>r.maxM>>r.maxR>>r.maxK;
        assert(f&&r.order>0&&r.count==end-start);
        r.sum=parse(data);done[i]=1;
    }
    in.close();
    ofstream log(path+".log",ios::app);assert(log);
    int nr=0;
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<z;i++){
        if(done[i])continue;
        auto& job=jobs[i];Task task;
        task.init(*job.in,a.h,a.k);
        subspaces(job.in->t,a.h,job.start,job.end,1,[&](auto r){task.visit(r);});
        auto& r=results[i];r=task.st;
        assert(r.count==job.end-job.start);
        ostringstream s;
        s<<i<<" "<<job.in->id<<" "<<job.start<<" "<<job.end<<" "<<r.order<<" "<<decimal(r.sum)<<" ";
        r.output(s);s<<"\n";
        #pragma omp critical
        {
            log<<s.str();if(!(++nr%128))log.flush();assert(log);
        }
    }
    log.close();assert(log);
    ofstream parts(path+".parents");assert(parts);
    Stats all;
    for(int i=0;i<z;){
        auto p=jobs[i].in;U val=0;u64 cnt=0,o=results[i].order;
        while(i<z&&jobs[i].in==p){
            auto& r=results[i];all.add(r);assert(r.order==o);
            cnt+=r.count;increment(val,r.sum);i++;
        }
        assert(cnt==gaussian(p->t,a.h));
        if(val%o){cerr<<a.name()<<" id="<<p->id<<" "<<decimal(val)<<" / "<<o<<endl;abort();}
        parts<<p->id<<" "<<decimal(val/o)<<" "<<o<<" "<<cnt<<"\n";
        increment(all.sum,val/o);
    }
    parts.close();assert(parts);
    if(a.ref!="-")assert(parse(a.ref)==all.sum);
    double wall=omp_get_wtime()-begin,used=double(clock()-before)/CLOCKS_PER_SEC;
    ostringstream s;s<<a.name()<<" "<<decimal(all.sum)<<" "<<a.ref<<" "<<z<<" ";
    all.output(s);
    s<<" "<<fixed<<setprecision(6)<<used<<" "<<wall<<" "<<0<<" "<<nr<<"\n";
    ofstream out(path+".txt");out<<s.str();out.close();assert(out);
    cout<<s.str()<<flush;
}
#endif

#ifdef NDEBUG
#error assertions required
#endif
#include "hoch_pc.hpp"
#ifdef KETTEN
#include "erganz.hpp"
#endif
#include <numeric>
#include <functional>
#include <stdexcept>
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
struct Stats{int maxR=0;u64 work=0;};
inline u64 two(int i){return one(i);}
#define LOOP(i,s) BITS(i,s)
#include "polynom.hpp"
#include "bool.hpp"
struct ProfileRun{
    u64 frames=0,acts=0,nodes[14]{};
    int mx[14]{};
    U total=0;
#ifdef TEIL
    U cyclic=0;
#endif
    double estimate=0;
    void plus(const ProfileRun& b){
        frames+=b.frames;acts+=b.acts;estimate+=b.estimate;
        for(int i=1;i<14;i++){
            mx[i]=max(mx[i],b.mx[i]);nodes[i]+=b.nodes[i];
        }
    }
    void show(ostream& f,int c)const{
        f<<frames<<" "<<acts;
        for(int i=1;i<=c-2;i++)f<<" "<<nodes[i]<<"/"<<mx[i];
    }
};
static double cpu(){
    timespec t{};assert(!clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t));return t.tv_sec+1e-9*t.tv_nsec;
}
struct Engine:PC{
    ProfileRun stats;
    int sample;
    mt19937_64 rnd;
    using Group=vector<Map>;
    Engine(const Profile& a,int limit):PC(a),sample(limit),rnd(990){}
#ifdef TEST
    // Alle Tripel und beide Seiten der Bildgleichungen vollständig sammeln.
    // Diesmal werden auch die durch die Gewichtsgrenze entfallenen
    // Überlappungen einbezogen und alle Ebenen des Ergebnisses geprüft.
    void audit(const Map& u,const Group& h,int t){
        images(u);
        for(int i=0;i<(int)h.size();i++){
            U a=big(i);
            for(int j=0;j<n;j++){
                for(int r=0;r<n;r++)im[j][r]&=~a;
                BITS(s,u32(h[i][j]))im[j][low(s)]|=a;
            }
        }
        for(int j=0;j<n;j++)for(int i=0;i<=j;i++){
            int w=i==j?wt[i]+1:wt[i]+wt[j];
            Word a=im[j],b;
            mul(a,im[i],~U(0),0,c);
            if(i!=j){b=im[i];mul(b,im[j],~U(0),0,c);}
            for(int r=0;r<n;r++)if(U x=rel[j][i][r])mul(b,im[r],x,0,c);
            for(int r=0;r<n&&wt[r]<=w+t;r++)assert(a[r]==b[r]);
            for(int s=0;s<=i;s++){
                Word left=pairword(j,i),right;add(left,s,~U(0),c);
                right[j]=~U(0);mul(right,pairword(i,s),~U(0),0,c);
                int z=j==i?wt[j]+1+wt[s]:i==s?wt[j]+wt[i]+1:wt[j]+wt[i]+wt[s];
                for(int r=0;r<n&&wt[r]<=z+t;r++)assert(left[r]==right[r]);
            }
        }
    }
#endif
    // Letzte Stufe für diagonale Identität. Die Spalten sind affinlinear
    // im vorletzten Schwanz, denn die Bildänderungen beginnen mindestens bei 1.
    U finish(int t,int s,const U* forms,const Group& h){
        const auto& cols=X[t];int a=h.size(),q=a+shift[t+1].size(),m=X[t+1].size();
        assert(q<64&&m<64&&s<63&&2*t>t+1);
        images(id);
        for(int i=0;i<a;i++)for(int j=0;j<n;j++)
            BITS(b,u32(h[i][j]^id[j]))im[j][low(b)]|=big(i);
        for(int i=a;i<q;i++){auto [j,r]=shift[t+1][i-a];im[j][r]|=big(i);}
        u64 val[64][64],curr[64],prev=0;U total=0;
        for(int bit=0;bit<=s;bit++){
            U v=1|(bit?big(bit):0);
            for(size_t i=0;i<cols.size();i++)at(cols[i])=-U(parity(forms[i]&v));
            int j=0;
            errors(t+1,[&](U x,int){
                assert(!(x>>q));
                if(bit)val[bit-1][j]=u64(x)^curr[j];
                else curr[j]=x;
                j++;
            });
            assert(j==m);
        }
        clear(t);
        for(u64 x=0;x<one(s);x++){
            if(x){auto& row=val[low(x)];for(int j=0;j<m;j++)curr[j]^=row[j];}
            u64 piv[64]{};int rank=0;
            for(int j=0;j<m;j++){
                u64 y=curr[j];
                while(y){
                    int k=high(y);
                    if(!piv[k]){piv[k]=y;rank++;break;}
                    y^=piv[k];
                }
            }
            stats.mx[t+1]=max(stats.mx[t+1],m-rank);
            increment(total,big(m-rank));
        }
        stats.nodes[t+1]+=one(s);
        return total;
    }
    struct Lift{
        u64 left[64]{},piv=0;U right[64]{};
        void put(u64 y,U v,Aff& eq){
            while(y){
                int j=high(y);
                if(!left[j]){left[j]=y;right[j]=v;piv|=one(j);return;}
                y^=left[j];v^=right[j];
            }
            eq.put(v);
        }
        u64 back(u64 a,U x)const{
            BITS(b,piv){
                int i=low(b);
                if(parity(x&right[i])^par(a&left[i]))a|=one(i);
            }
            return a;
        }
    };
    U solve(int t,const Map& g,const Map& diag,const Group& h,double scale){
        stats.nodes[t]++;
        const auto& cols=X[t];
        int m=cols.size(),a=h.size(),q=a+shift[t].size();
        assert(q<64);
        Aff eq;
        for(int i=0;i<m;i++)at(cols[i])=big(i);
        for(int w=3;w<=c-t;w++){
            triple(w,w+t,[&](U x){eq.put(Aff::form(x));});
            if(eq.bad){clear(t);return 0;}
        }
        // Unipotente Erzeuger und die neuen Elementaränderungen.
        images(id);
        for(int i=0;i<a;i++)for(int j=0;j<n;j++)
            BITS(b,u32(h[i][j]^id[j]))im[j][low(b)]|=big(i);
        for(int i=a;i<q;i++){
            auto [j,s]=shift[t][i-a];im[j][s]|=big(i);
        }
        u64 rows[128],via[128]{},pivot[64]{};
        int r=0,rank=0;
        errors(t,[&](U x,int j){assert(!(x>>q));rows[r++]=x;});
        assert(r==m);
        for(int i=0;i<m;i++){
#ifdef WECHSEL
            int j=m-1-i;
#else
            int j=i;
#endif
            u64 y=rows[j];
            while(y){
                int l=high(y);
                if(!pivot[l]){pivot[l]=y;eq.put(big(j));rank++;break;}
                y^=pivot[l];
            }
        }
        if(eq.bad){clear(t);return 0;}
        bool trivial=diag==id;
        Lift lift;
        if(!trivial){
            for(int i=0;i<m;i++){
                int j=cols[i].s;BITS(b,u32(diag[j]))via[i+low(b)-j]^=rows[i];
            }
            images(g);r=0;
            errors(t,[&](U x,int j){lift.put(via[r++],Aff::form(x),eq);});
        }else if(t<c-2
#ifdef TEST
          ||true
#endif
        ){
            for(int i=0;i<m;i++)lift.put(rows[i],0,eq);
        }
        clear(t);
        if(eq.bad)return 0;
        U forms[128];
        int dim0=eq.solution(forms,m);
        stats.mx[t]=max(stats.mx[t],dim0);
#ifndef TEST
        if(t==c-2)return big(dim0);
#endif
        assert(__builtin_popcountll(lift.piv)==rank&&dim0<63);
        auto apply=[&](Map u,u64 code,bool outer=false){
            BITS(b,code){
                int i=low(b);
                if(i<a)u=prod(u,h[i],t);
                else{auto [j,s]=shift[t][i-a];u[j]^=outer?diag[s]:unit(s);}
            }
            return u;
        };
        Group next;next.reserve(q-rank);
        BITS(b,(one(q)-1)^lift.piv)next.push_back(apply(id,lift.back(b&-b,0)));
        if(!sample&&trivial&&t==c-3&&t>=2&&dim0>=3&&X[t+1].size()<64)return finish(t,dim0,forms,next);
#ifdef TEST
        U z0=0;u64 test=(rnd()|1);
        for(int i=0;i<m;i++){
            bool bit=parity(forms[i]&test);
            at(cols[i])=-U(bit);if(bit)z0|=big(i);
        }
        audit(trivial?id:apply(g,lift.back(0,z0|Aff::C),true),next,t);
        if(t==c-2){clear(t);return big(dim0);}
#endif
        U ans=0;
        u64 lim=one(dim0),stride=1;
        if(sample)while(lim/stride>u64(sample))stride*=2;
        double before=sample?cpu():0;
        for(u64 j=0;j<lim;j+=stride){
            u64 val=j+(stride==1?0:rnd()%stride);
            U z=0;
            for(int i=0;i<m;i++){
                bool bit=parity(forms[i]&((U(val)<<1)|1));
                at(cols[i])=-U(bit);
                if(bit)z|=big(i);
            }
            Map up=trivial?id:apply(g,lift.back(0,z|Aff::C),true);
            increment(ans,solve(t+1,up,diag,next,scale*stride));
        }
        if(stride>1)stats.estimate+=(cpu()-before)*(stride-1)*scale;
        clear(t);
        return ans;
    }
    #include "anbau.hpp"
#ifdef LINKSVOR
    #include "links.hpp"
#endif
     bool full=false;
    void frame(int w,const vector<Diag>& gs){
#ifdef ACHSE
        if(w==5&&dim[3]==1&&rel[start[3]][start[3]][start[4]])return;
#endif
        if(w>c){
            stats.frames++;
#ifdef SIEB
            Aff eq;
            for(int i=0;i<int(X[1].size());i++)at(X[1][i])=big(i);
            for(int v=3;v<c&&!eq.bad;v++)triple(v,v+1,[&](U x){eq.put(Aff::form(x));});
            clear(1);
            if(eq.bad)return;
#endif
            for(auto& g:gs){
                stats.acts++;
#ifdef LINKSVOR
                auto count=links(g.g);
#ifdef DIREKTVERGLEICH
                assert(count==anbau(g.g));
#endif
#else
                auto count=anbau(g.g);
#endif
#ifdef GEGENAN
                if(!sample){auto old=solve(1,g.g,g.g,{},1);if(count!=old){cerr<<"Rahmen "<<stats.frames<<" Aktion "<<stats.acts<<" id "<<(g.g==id)<<" "<<decimal(count)<<" != "<<decimal(old)<<endl;abort();}}
#endif
                if(!sample)increment(stats.total,count,g.w);
#ifdef TEIL
                assert(dim[3]==1&&dim[4]==1);
                if(!sample&&rel[start[3]][start[3]][start[4]])increment(stats.cyclic,count,g.w);
#endif
            }
            return;
        }
        auto kernel=lines(w);
#ifdef ACHSENSIEB
        // b4, Fall II ab drei Einsen. Die Quadrate in den Gewichten
        // 3 bis 5 haben keine führenden Komponenten.
        if(w<=5){
            assert(dim[w]==1);
            u32 mask=0;
            for(int i=0;i<int(R[w].size());i++)if(R[w][i].j==R[w][i].i)mask|=unit(i);
            u32 piv[32]={};vector<u32> next;
            for(u32 v:kernel){
                while(v&mask){
                    auto j=low(v&mask);
                    if(!piv[j]){piv[j]=v;break;}
                    v^=piv[j];
                }
                if(!(v&mask))next.push_back(v);
            }
            kernel.swap(next);
        }
#endif
        int k=dim[w],t=kernel.size();
        if(t<k)return;
        assert(t<32);
        U limit=1;
        for(int i=1;i<=k;i++){
            limit*=one(t-k+i)-1;
            assert(!(limit%(one(i)-1)));limit/=one(i)-1;
        }
        assert(!(limit>>64));
        Piv<u32> co;for(int i=0;i<t;i++)co.add(kernel[i],unit(i));
        subspaces(t,k,0,u64(limit),1,[&](auto v){
            u32 row[6];Piv<u32> sub;
            for(int i=0;i<k;i++){row[i]=app(kernel.data(),v[i]);sub.add(row[i],unit(i));}
#ifdef ACHSENSIEB
            if(w==3){
                Piv<u32> rank;
                for(int j=d;j<start[3];j++){
                    u32 x=0;
                    for(int i=0;i<d;i++)if(row[0]&unit(pos[j][i]))x|=unit(i);
                    rank.add(x);
                }
                if(rank.rank!=2)return;
            }
            if(w==5){
                u32 mask=0;
                for(int j=d;j<start[3];j++)mask|=unit(pos[start[3]][j]);
                if(!(row[0]&mask))return;
            }
#endif
            for(int i=0;i<(int)R[w].size();i++){
                auto [j,u]=R[w][i];
                for(int s=0;s<k;s++)rel[j][u][start[w]+s]=-U((row[s]>>i)&1);
            }
            vector<Diag> ng;ng.reserve(gs.size());
            for(auto& g:gs){
                Diag z=g;bool ok=true;u32 out[6];
                for(int i=0;i<k;i++){
                    u32 x=out[i]=g.id?row[i]:transform(w,g.g,row[i]);u32 y=sub.project(x);
                    if(x){ok=false;if(!full)break;}
                    BITS(a,y)z.g[start[w]+low(a)]|=unit(start[w]+i);
                }
                if(ok)ng.push_back(z);
                else if(full){
                    for(int i=0;i<k;i++)out[i]=co.coords(out[i]);
                    for(int i=0;i<k;i++){
                        int j=i;
                        for(int l=i+1;l<k;l++)if(low(out[l])<low(out[j]))j=l;
                        swap(out[i],out[j]);u32 pivot=out[i]&-out[i];
                        for(int l=0;l<k;l++)if(l!=i&&(out[l]&pivot))out[l]^=out[i];
                    }
                    if(lexicographical_compare(out,out+k,v,v+k))return;
                }
            }
            if(!full&&ng.empty())return;
            assert(!ng.empty());
            if(full){
                assert(gs.size()%ng.size()==0);
                for(auto& a:ng)a.w*=gs.size()/ng.size();
            }
            frame(w+1,ng);
        });
    }
    void run(const Parent& p){
#ifdef KETTEN
        assert(dim[3]==1&&dim[4]==1&&c>=5);
        Piv<u32> E;for(auto u:p.q)E.add(u);bool admit=false;
        for(u32 C=1;C<unit(d)&&!admit;C++){Piv<u32> factors;
            for(int i=0;i<d;i++){u32 x=0;BITS(b,C)x^=unit(mon[i][low(b)]);factors.add(E.rem(x));}
            admit=factors.rank<=d-2;
        }
        if(!admit)return;
#endif
        Key key={p.order,p.id};
        vector<Diag> gs;
        Base b{};b.init(p,dim[3]);
        for(auto [j,i]:R[2]){
            BITS(s,b.q[mon[i][j]])rel[j][i][d+low(s)]=~U(0);
        }
#ifdef TEST
        assert(int(lines(3).size())==p.t);
#endif
        auto insert=[&](const vector<int>& u,u64 w){
            auto a=b.make(u,w);Diag g{};g.w=w;g.id=a.identity;
            for(int i=0;i<d;i++)g.g[i]=a.G.col[i];
            for(int i=0;i<b.e;i++)g.g[d+i]=a.H.col[i]<<d;
            gs.push_back(g);
        };
        full=p.orderGL<=192||!table.contains(key);
        if(!full){
            assert(ord.at(key)==p.orderGL);
            for(auto& [w,u]:table.at(key))insert(u,w);
        }else{
            assert(p.orderGL<=1600);
            for(auto& u:aut_matrices(d,p.q,false))insert(u,1);
            assert(gs.size()==p.orderGL);
        }
        frame(3,gs);
        if(sample)return;
        if(stats.total%p.orderGL){cerr<<"Rest "<<p.id<<" "<<decimal(stats.total)<<" / "<<p.orderGL<<"\n";abort();}
    }
};
void run(const Profile& a,string prefix,int take,int sample){
    prepare(a.d);
    vector<const Parent*> ps;
#ifdef KETTEN
    for(auto& p:lists.at({a.d,a.e}))if(p.t>=3)ps.push_back(&p);
#else
    for(auto& p:lists.at({a.d,a.e}))if(p.t>=a.name[2]-'0')ps.push_back(&p);
#endif
    int size=ps.size();
    if(sample&&take>0){
        mt19937_64 rnd(191);
        map<int,vector<const Parent*>> groups;
        for(auto p:ps)groups[p->t].push_back(p);
        ps.clear();
        for(auto& [k,v]:groups){
            shuffle(v.begin(),v.end(),rnd);
#ifdef SIEB
            cerr<<"Stratum "<<k<<" "<<v.size()<<endl;
            if(sample>1)v.resize((v.size()+sample-1)/sample);
            else
#endif
            v.resize(min(int(v.size()),take));
            ps.insert(ps.end(),v.begin(),v.end());
        }
    }
    int z=ps.size();double w0=omp_get_wtime();clock_t before=clock();
    vector<ProfileRun> st(z);
    vector<char> done(z);
    string path="work/"+prefix+a.name;
    ofstream log;
    if(!sample){
        assert(prefix.starts_with("hoch_"));
        ifstream prev(path+".log");string line;uintmax_t len=0;
        while(getline(prev,line)){
            if(prev.eof()){filesystem::resize_file(path+".log",len);break;}
            len+=line.size()+1;
            istringstream f(line);int i,id;u64 order;string val;
            f>>i>>id>>order>>val;
            assert(f&&i>=0&&i<z&&!done[i]&&ps[i]->id==id&&ps[i]->orderGL==order);
            auto& e=st[i];e.total=parse(val);f>>e.frames>>e.acts;
            for(int j=1;j<=a.c-2;j++){char ch;f>>e.nodes[j]>>ch>>e.mx[j];assert(ch=='/');}
#ifdef TEIL
            f>>val;e.cyclic=parse(val);
            assert(e.cyclic<=e.total&&e.cyclic%order==0);
#endif
            assert(f&&e.total%order==0);done[i]=1;
        }
        log.open(path+".log",ios::app);assert(log);
    }
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<z;i++){
        if(done[i])continue;
        auto& p=*ps[i];
        Engine engine(a,sample);
        auto start=cpu();
        engine.run(p);
        auto& r=st[i];r=engine.stats;
        if(sample)cerr<<"Probe "<<p.t<<" "<<p.id<<" "<<r.frames<<" "<<r.acts<<" "<<cpu()-start<<endl;
        if(!sample){
            ostringstream buf;
            buf<<i<<" "<<p.id<<" "<<p.orderGL<<" "<<decimal(r.total)<<" ";r.show(buf,a.c);
#ifdef TEIL
            assert(r.cyclic<=r.total&&r.cyclic%p.orderGL==0);
            buf<<" "<<decimal(r.cyclic);
#endif
            buf<<"\n";
            #pragma omp critical
            {log<<buf.str()<<flush;assert(log);}
        }
    }
    ProfileRun all;
    for(int i=0;i<z;i++){
        all.plus(st[i]);
        if(!sample)increment(all.total,st[i].total/ps[i]->orderGL);
    }
    double sec=double(clock()-before)/CLOCKS_PER_SEC;
    rusage ru{};getrusage(RUSAGE_SELF,&ru);
    ostringstream s;
    s<<a.name<<" "<<(sample?"Probe":decimal(all.total))<<" "<<a.ref<<" "<<size<<" "<<z<<" ";
    all.show(s,a.c);s<<" "<<fixed<<setprecision(5)<<sec<<" "<<omp_get_wtime()-w0<<" "<<ru.ru_maxrss<<" "<<(sec+all.estimate)*size/max(1,z)<<"\n";
#ifndef KETTEN
    if(!sample&&a.ref!="-"&&a.ref!=decimal(all.total)){cerr<<s.str();abort();}
#endif
    if(!sample){ofstream f(path+".txt");f<<s.str();f.close();assert(f);}
    cout<<s.str()<<flush;
}
int main(int argc,char** argv){
    assert(argc>=3);
    read_data();
#ifdef KETTEN
    more();
#endif
    string prefix=argv[1],order=argv[2];
    int take=0,sample=0;
    if(prefix=="pilot"){assert(argc>=5);take=stoi(argv[3]);sample=stoi(argv[4]);assert(sample>0);}
    if(order=="all"||order=="eich"||order=="ziel"){
        for(auto& a:plan)if(order=="all"||(a.ref=="-")== (order=="ziel"))run(a,prefix,take,sample);
    }else{
        istringstream in(order);string s;
        while(in>>s){
            auto it=find_if(plan.begin(),plan.end(),[&](auto& a){return a.name==s;});
            assert(it!=plan.end());run(*it,prefix,take,sample);
        }
    }
    return 0;
}

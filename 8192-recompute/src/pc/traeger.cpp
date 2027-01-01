#include "modell.hpp"
#define main vier_main
#include "vier.cpp"
#undef main
struct Inc: Task{
    U mat[16][8]{},altcol[16]{};int na=0;
    u64 pairs=0;int step=1;
    // Zu einer skalaren letzten Schicht gehört eine Abbildung in T.
    // Parametrisieren nach ihrem Zeilenraum im Dual der m Quellen.
    void matrices(){
        int e=b.e,d=b.d,m=b.m,D=b.D;
        assert(e*(d+D)<=128&&b.t<=15&&m*b.h<32);
        for(int i=0;i<e;i++)for(int j=i+1;j<e;j++){
            U v=U(b.E[j])<<((D+d)*i+d);
            v^=U(b.E[i])<<((D+d)*j+d);
            altcol[na++]=v;
        }
        for(int t=0;t<b.t;t++)for(int j=0;j<e;j++){
            int off=j*(D+d);
            u32 u=b.syz[t]>>(m*j)&(unit(m)-1);
            for(int i=0;i<d;i++){
                U x=(u>>d&1)?unit(i):0;
                BITS(s,u&b.mask)x^=U(1)<<(d+mon[i][loBit(s)]);
                mat[t][i]|=x<<off;
            }
            U x=u&b.mask;
            BITS(s,u&b.mask)x^=U(1)<<(d+mon[loBit(s)][loBit(s)]);
            mat[t][d]|=x<<off;
        }
    }
    struct Move{const Auto* g;u32 y[6]{};};
    vector<Move> fixA;vector<const Auto*> fixX;
    bool moveSpace(const u32* a,int r){
        fixA.clear();
        Piv<u32> p;for(int j=0;j<r;j++)p.add(a[j],unit(j));
        for(auto& g:elem){
            Move m{&g};u32 im[6];bool stable=true;
            for(int j=0;j<r;j++){
                im[j]=g.G.pull(a[j]&b.mask,b.d)|(a[j]&unit(b.d));
                u32 y=im[j];m.y[j]=p.project(y);
                if(y)stable=false;
            }
            if(stable){fixA.push_back(m);continue;}
            if(full){
                for(int j=0;j<r;j++){
                    int l=j;
                    for(int i=j+1;i<r;i++)if(loBit(im[i])<loBit(im[l]))l=i;
                    swap(im[l],im[j]);u32 bit=im[j]&-im[j];
                    for(int i=0;i<r;i++)if(i!=j&&(im[i]&bit))im[i]^=im[j];
                }
                if(lexicographical_compare(im,im+r,a,a+r))return false;
            }
        }
        return true;
    }
    bool moveTensor(const u32* src,int r){
        fixX.clear();
        for(auto& m:fixA){
            if(m.g->identity){fixX.push_back(m.g);continue;}
            u32 v[6]{};
            for(int j=0;j<r;j++){
                u32 y=app(m.g->sy,src[j]);
                BITS(i,m.y[j])v[loBit(i)]^=y;
            }
            int j=0;while(j<r&&v[j]==src[j])j++;
            if(j==r)fixX.push_back(m.g);
            else if(full&&v[j]<src[j])return false;
        }
        assert(!fixX.empty());return true;
    }
    void pairvisit(const u32* row,u32 chi,u32 alt){
        st.count++;
        Layer u(b,row);stabilizer.clear();weights.clear();
        for(const auto* gp:fixX){const auto& g=*gp;
            Lift f{};int z=u.image(g,f,full);
            if(z<0)return;
            if(z)continue;
            u32 y=u.imagePair(f,chi);
            assert(y==chi);
            if(y!=chi)continue;
            Matrix v{};v.col[0]=1;
            Act a{g.identity,g.G,g.H,f.R,f.inv,v,v,{}};
            copy_n(g.sym,b.D,a.sym);
            stabilizer.push_back(a);weights.push_back(g.weight);
        }
        assert(!stabilizer.empty());st.lower++;
#ifdef WORT
        Wort::Frame sys(u,1,&chi,&alt);
        if(!sys.au->valid())return;
        klassen();
#else
        K4System sys;sys.init(u,1,&chi,&alt);
        if(!sys.prepare())return;
#endif
        st.admit++;U total=0;
        for(size_t i=0;i<stabilizer.size();i++){
#ifdef WORT
            if(weights[i]){increment(total,sys.count(stabilizer[i],st),weights[i]);st.fix++;}
#else
            EffResult z=eval_effective(sys,stabilizer[i]);st.fix++;
            increment(total,z.count,weights[i]);
            assert(!__builtin_add_overflow(st.work,z.work,&st.work));
#endif
        }
        if(full){
            u64 o=stabilizer.size();assert(st.order%o==0&&total%o==0);
            assert(!__builtin_mul_overflow(total/o,U(st.order),&total));
        }
        increment(st.sum,total);
    }
    void enumerate(int r,const u32* a){
        if(!moveSpace(a,r))return;
        int t=b.t,h=b.h;Piv<U> p;
        assert(na+r*t<127);
        for(int i=0;i<na;i++){p.add(altcol[i],U(1)<<(r*t+i));assert(p.rank==i+1);}
        U ker[64]{};int s=0;
        for(int j=0;j<r;j++)for(int i=0;i<t;i++){
            U x=app(mat[i],a[j]);
            U v=p.add(x,U(1)<<(j*t+i));
            if(v){assert(s<62);ker[s++]=v;}
        }
        u64 num=gaussian(t-r,h-r);U x=0;
        for(u64 i=1;i<one(s);i++){
            x^=ker[loBit(i)];
            u32 src[6],row[6],used=0;
            for(int j=0;j<r;j++)row[j]=src[j]=(x>>(j*t))&(unit(t)-1);
            bool ok=true;
            for(int j=0;j<r;j++){
                if(!row[j]){ok=false;break;}
                u32 bit=row[j]&-row[j];used|=bit;
                for(int l=0;l<r;l++)if(l!=j&&(row[l]&bit))row[l]^=row[j];
            }
            if(!ok)continue;
            if(!moveTensor(src,r))continue;
            st.upper++;
            auto action=[&](const u32* extra){
                u32 v[6];copy_n(row,r,v);
                for(int j=r;j<h;j++)v[j]=_pdep_u32(extra[j-r],~used);
                for(int j=0;j<h;j++){
                    int l=j;
                    for(int i=j+1;i<h;i++)if(loBit(v[i])<loBit(v[l]))l=i;
                    swap(v[l],v[j]);u32 bit=v[j]&-v[j];
                    for(int i=0;i<h;i++)if(i!=j&&(v[i]&bit))v[i]^=v[j];
                }
                u32 chi=0;
                for(int j=0;j<h;j++){
                    u32 q=0;
                    for(int l=0;l<r;l++)if(src[l]&(v[j]&-v[j]))q^=a[l];
                    chi|=q<<(j*b.m);
                }
                assert(chi);pairvisit(v,chi,x>>(r*t));
            };
            u64 first=(step-(pairs%step))%step;
            if(first<num){
                if(h==r)action(nullptr);
                else subspaces(t-r,h-r,first,num,step,action);
            }
            pairs+=num;
        }
    }
    void go(const Parent& in,int h,int stride){
        init(in,h,1);matrices();step=stride;
        for(int r=1;r<=min(h,b.m);r++)
            subspaces(b.m,r,0,gaussian(b.m,r),1,[&](auto a){enumerate(r,a);});
        if(step==1)assert(st.sum%st.order==0&&pairs==st.count);
    }
};
int main(int argc,char**argv){
    assert(argc>=3);
    read_data();int step=stoi(argv[1]);string sel=argv[2];
    for(auto a:plan)if(a.k==1&&(sel=="e"?a.ref!="-":sel.find(a.name())!=string::npos)){
        auto& ps=lists.at({a.d,a.e});prepare(a.d);double t0=omp_get_wtime();
        Stats all;u64 pairs=0;
        string fn=string("work/")+(getenv("INCP")?getenv("INCP"):"j")+a.name();
        ofstream log;set<int> done;
        if(step==1){
            ifstream f(fn+".log");int id;string x;u64 n;
            while(f>>id>>x>>n){assert(done.insert(id).second);increment(all.sum,parse(x));pairs+=n;}
            assert(f.eof()||!f.is_open());log.open(fn+".log",ios::app);
        }
        #pragma omp parallel for schedule(dynamic)
        for(size_t i=0;i<ps.size();i++){
            auto& p=ps[i];if(p.t<a.h||done.count(p.id))continue;
            Inc u;u.go(p,a.h,step);
            #pragma omp critical
            {
                if(step==1){
                    U x=u.st.sum/u.st.order;increment(all.sum,x);
                    log<<p.id<<" "<<decimal(x)<<" "<<u.pairs<<endl;assert(log);
                }
                pairs+=u.pairs;all.add(u.st);
            }
        }
        if(step==1&&a.ref!="-")assert(parse(a.ref)==all.sum);
        ostringstream z;z<<a.name()<<" "<<decimal(all.sum)<<" "<<a.ref<<" "<<step<<" "<<pairs<<" ";
        all.output(z);z<<" "<<omp_get_wtime()-t0<<endl;
        if(step==1){ofstream f(fn+".txt");f<<z.str();}
        cout<<z.str()<<flush;
    }
}

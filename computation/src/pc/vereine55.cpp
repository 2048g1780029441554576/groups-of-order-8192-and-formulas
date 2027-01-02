#include "achsenbasis.hpp"
#include "pack.hpp"
#include <filesystem>
#include <mutex>
struct Shard{
    struct Q{uint16_t x[5],hash;unsigned prev;};
    vector<unsigned> head;
    deque<Q> data;
    mutex m;
    bool add(const List& q,paare::Solver& a,u64 h){
        lock_guard<mutex> lock(m);
        if(head.empty())head.resize(1<<15);
        unsigned& root=head[h&32767];uint16_t hi=h>>15;
        for(auto j=root;j;j=data[j-1].prev){
            auto& v=data[j-1];if(hi!=v.hash)continue;
            paare::Solver other(5,List(v.x,v.x+5));
            if(a.equivalent(other))return false;
        }
        Q k{};copy_n(q.data(),5,k.x);k.hash=hi;k.prev=root;
        data.push_back(k);root=data.size();
        return true;
    }
};
Shard buckets[1024];Pack pack55;
using Path=filesystem::path;
constexpr u64 group=9999360;
bool distinct(const List& q){
    paare::Solver a(5,q);u64 h=a.hash();return buckets[h&1023].add(q,a,h>>10);
}
struct Pipe{
    int d=5,e=5;
    vector<u64> out;
    void submit(const List& q){
        paare::Solver a(5,q);u64 h=a.hash();
        if(!buckets[h&1023].add(q,a,h>>10))return;
        int t=syzygies(5,q).size();u64 o=a.order();
        assert(t>=2&&o&&group%o==0);
        u64 v=pack55.encode(q,t,o);
        out.push_back(v);
    }
    int extend(List q){
        Base b;b.init({d+e-1,0,d,q},1);int D=b.D;
        u32 mask=0;for(int i=0;i<D;i++)if(!b.quadratic.b[i])mask|=unit(i);
        int f=D-e+1;assert(__builtin_popcount(mask)==f);
        struct Map{
            u32 lo[512],hi[512];
            u32 act(u32 x)const{return lo[x&511]^hi[x>>9];}
        };
        vector<Map> gens;
        for(auto& g:aut_matrices(d,q,true)){
            Auto a=b.make(g,1);u32 v[18];bool id=true;
            for(int i=0;i<f;i++){
                u32 r=b.quadratic.rem(a.sym[loBit(_pdep_u32(unit(i),mask))]);
                v[i]=_pext_u32(r,mask);id&=(v[i]==unit(i));
            }
            if(id)continue;
            Map m{};for(int i=1;i<512;i++){
                int k=loBit(v32(i));
                if(k<f)m.lo[i]=m.lo[i&(i-1)]^v[k];
                if(k+9<f)m.hi[i]=m.hi[i&(i-1)]^v[k+9];
            }
            gens.push_back(m);
        }
        vector<unsigned char> seen(unit(f));
        vector<u32> orbit;int n=0;
        for(u32 i=1;i<unit(f);i++)if(!seen[i]){
            orbit.clear();orbit.push_back(i);seen[i]=1;
            for(size_t j=0;j<orbit.size();j++)for(auto& gen:gens){
                u32 v=gen.act(orbit[j]);if(!seen[v]){seen[v]=1;orbit.push_back(v);}
            }
            q.push_back(_pdep_u32(i,mask));
            submit(q);q.pop_back();n++;
        }
        return n;
    }
};
struct Multi{
    double start=omp_get_wtime();
    string prefix;
    int step,block=0,skip=0;
    u64 nr=0;
    ofstream out,large,journal;
    U mass=0;
    map<int,u64> hist;
    Multi(int s,string path):prefix(path),step(s){
        ifstream f(path+".log");int b;u64 n,h;
        while(f>>b>>n>>h){assert(b==skip+1);skip=b;nr=n;}
        assert(f.eof()||!f.is_open());
        if(skip){
            filesystem::resize_file(path+".bin",nr*8);
            filesystem::resize_file(path+".big",h*8);
            ifstream old(path+".bin",ios::binary);u64 x;List q;
            for(u64 i=0;i<nr;i++){
                old.read((char*)&x,8);assert(old);
                pack55.decode(x,q);assert(distinct(q));
            }
        }
        out.open(path+".bin",ios::binary|ios::app);
        large.open(path+".big",ios::binary|ios::app);
        journal.open(path+".log",ios::app);
        assert(out&&large&&journal);
    }
    void apply(const vector<List>& jobs,bool add){
        if(++block<=skip)return;
        vector<vector<u64>> answers(jobs.size());
        #pragma omp parallel for schedule(dynamic,4)
        for(size_t i=0;i<jobs.size();i++){
            Pipe p;
            if(add)p.extend(jobs[i]);else p.submit(jobs[i]);
            answers[i]=move(p.out);
        }
        List q;
        for(auto& row:answers){
            for(auto v:row){
                nr++;
                if((v>>56)==255){
                    pack55.decode(v,q);u64 o=aut_order(5,q);
                    assert(o>192&&o<(u64(1)<<32));u64 line=(nr<<32)|o;large.write((char*)&line,8);
                }
            }
            if(!row.empty())out.write((char*)row.data(),row.size()*8);
        }
        out.flush();large.flush();assert(out&&large);
        journal<<block<<" "<<nr<<" "<<large.tellp()/8<<endl;assert(journal);
        if(block%10==0)cerr<<block<<" "<<nr<<" "<<omp_get_wtime()-start<<endl;
    }
    void run(string file){
        ifstream f("work/E54");int id,d,t,n;List q(4);vector<List> jobs;
        while(f>>id>>d>>t>>n){
            for(auto& x:q)f>>x;
            assert(f&&d==5&&t>=2);
            if((id-1)%step)continue;
            jobs.push_back(q);
            if(jobs.size()==512){apply(jobs,true);jobs.clear();}
        }
        assert(f.eof()&&id>0);
        if(!jobs.empty()){apply(jobs,true);jobs.clear();}
        ifstream g(file,ios::binary);uint16_t x[5];
        while(g.read((char*)x,sizeof(x))){
            jobs.emplace_back(x,x+5);
            if(jobs.size()==262144){apply(jobs,false);jobs.clear();}
        }
        assert(g.eof()&&g.gcount()==0);
        if(!jobs.empty())apply(jobs,false);
        assert(skip<=block);
        cerr<<"Einträge "<<nr<<" in "<<omp_get_wtime()-start<<endl;
    }
};
int main(int argc,char**argv){
    prepare(5);Multi run(atoi(argv[1]),argv[2]);run.run(argv[3]);
}

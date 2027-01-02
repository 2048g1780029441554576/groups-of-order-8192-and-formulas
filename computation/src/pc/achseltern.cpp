#include <bits/stdc++.h>
#include <omp.h>
#include <immintrin.h>
#include "modell.hpp"
#include "iso.hpp"
using namespace std;
using List=vector<int>;
using Key=uint64_t;
struct Store {
    int d,e;
    struct Record{int q[5];int next;};
    unordered_map<Key,int> head;
    vector<Record> data;
    int64_t attempts=0,cmp=0;
    int axes(const List& q){
        Piv<v32> E;
        for(auto x:q)E.add(x);
        v32 m[8][8]{};
        for(int i=0;i<d;i++)for(int j=0;j<d;j++)m[i][j]=E.rem(unit(mon[i][j]));
        int count=0;
        for(int c=1;c<(1<<d);c++){
            Piv<v32> R;
            for(int i=0;i<d;i++)R.add(app(m[i],c));
            int k=d-R.rank;
            count+=(unit(k)-1)*(unit(k)-2)/6;
        }
        return count;
    }
    void submit(const List& q){
        attempts++;
        paare::Solver solver(d,q);
        int& i=head[solver.hash()];
        for(int j=i;j;j=data[j-1].next){
            auto& w=data[j-1];cmp++;
            paare::Solver b(d,List(w.q,w.q+e));if(solver.equivalent(b))return;
        }
        Record x{{},i};
        copy(q.begin(),q.end(),x.q);
        data.push_back(x);i=data.size();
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
    static U gl(int n,int k){U a=1;for(int i=0;i<k;i++){assert(!__builtin_mul_overflow(a,U(one(n)-one(i)),&a));}return a;}
    static U gauss(int n,int k){auto a=gl(n,k),b=gl(k,k);assert(!(a%b));return a/b;}
    void run(int step){
        assert((d==5&&e==5)||(d==6&&e==4)||(d>=3&&d<=5&&e==4));
        prepare(d);
        string file=d+e==10?"eltern.txt":"klein.txt";
        ifstream f("work/"+file);string line;
        int n=0,skips=0;
        double start=omp_get_wtime();
        while(getline(f,line)){
            istringstream in(line);int id,h,t,order;
            if(d+e==10)in>>id>>h>>t;else in>>order>>id>>h;
            if(h!=d)continue;
            int x;List q;while(in>>x)q.push_back(x);
            if(int(q.size())!=e-1)continue;
            if(d+e<10)t=syzygies(d,q).size();
            if(t<3||!axes(q))continue;
            n++;if(n%step!=1%step)continue;
            extend(q);
            if(n%500==0)cerr<<"bei "<<n<<" "<<attempts<<" "<<data.size()<<" "<<omp_get_wtime()-start<<endl;
        }
        assert(f.eof()&&n);
        cerr<<d<<e<<" "<<n<<" "<<attempts<<" "<<cmp<<" "<<data.size()<<" "<<omp_get_wtime()-start<<endl;
        U mass=0;int id=0;map<int,int> hist;
        for(auto& r:data){
            List q(r.q,r.q+e);
            int t=syzygies(d,q).size(),a=axes(q);
            assert(t>=3&&a);
            u64 o=aut_order(d,q);assert(gl(d,d)%o==0);
            mass+=gl(d,d)/o*a;
            hist[o>192?2:o>1?1:0]++;
            cout<<++id<<" "<<d<<" "<<t<<" "<<o;
            for(int i:q)cout<<" "<<i;
            cout<<"\n";
        }
        U ref=(unit(d)-1)*gauss(d,2)*gauss(d*(d+1)/2-2,e-2);
        cerr<<d<<e<<" "<<step<<" "<<hist[0]<<" "<<hist[1]<<" "<<hist[2]<<" "<<u64(mass)<<" "<<u64(ref)<<" "<<omp_get_wtime()-start<<endl;
        assert((ref>>64)==0&&mass<=ref&&(step!=1||mass==ref));
    }
};
int main(int argc,char** argv){
    Store a{};a.d=atoi(argv[1]);a.e=atoi(argv[2]);a.run(atoi(argv[3]));
}

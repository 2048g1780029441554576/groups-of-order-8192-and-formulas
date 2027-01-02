#include <bits/stdc++.h>
#include <omp.h>
#include "rang.hpp"
#include "block.hpp"
#include "iso.hpp"
namespace kl {
#include "modell.hpp"
}
using namespace Alt;
struct Build {
    int d,e;
    int submitted=0;
    vector<vector<int>> lst;
    unordered_map<w,vector<int>> bykey;
    Build(int a,int b):d(a),e(b){kl::prepare(d);}
    void add(const vector<int>& q){
        assert(int(q.size())==e);submitted++;
        paare::Solver solver(d,q);
        auto& candidates=bykey[solver.hash()];
        for(int idx:candidates){
            paare::Solver b(d,lst[idx]);if(solver.equivalent(b))return;
        }
        candidates.push_back(lst.size());lst.push_back(q);
    }
    int xy(int i,int j){return 1<<kl::mon[i][j];}
    // Anfügen einer Quadrik. Der bisherige Raum hat Träger in den ersten b Koordinaten.
    void extra(vector<int> q,int b){
        assert(b<=d);
        kl::Piv<u> old;
        for(int x:q)old.add(x);
        for(int l=0;l<=d-b;l+=2)for(int elliptisch=0;elliptisch<=(l>0);elliptisch++){
            int base=elliptisch?xy(b,b)^xy(b+1,b+1):0;
            for(int i=b;i<b+l;i+=2)base^=xy(i,i+1);
            for(int r=0;r<=min(b+1,d-b-l);r++)rref<u>(b+1,r,[&](u* m){
                auto span=old;
                int f=base;
                for(int i=0;i<r;i++){
                    int k=b+l+i;
                    for(int j=0;j<=b;j++)if(m[i]>>j&1)f^=xy(k,j<b?j:k);
                    for(int j=0;j<b;j++){
                        int x=0;
                        for(int h=0;h<=b;h++)if(m[i]>>h&1)x^=xy(j,h<b?h:j);
                        span.add(x);
                    }
                }
                vector<int> cosets={f};
                for(int i=0;i<b;i++)for(int j=i;j<b;j++){
                    int x=xy(i,j),z=cosets.size();
                    if(!span.rem(x))continue;
                    span.add(x);for(int h=0;h<z;h++)cosets.push_back(cosets[h]^x);
                }
                for(int a:cosets)if(old.rem(a)){
                    q.push_back(a);add(q);q.pop_back();
                }
            });
        }
    }
    void rank2(){
        ifstream f("work/zwei"+to_string(d));
        int a,b,x,y,t,n;
        while(f>>a>>b>>x>>y>>t){
            assert(a==d&&t>=2);
            for(int i=0,j;i<t;i++)f>>j;
            f>>n;for(int i=0;i<n;i++){w j;f>>j;}
            assert(f);
            extra({x,y},b);
        }
        assert(f.eof()&&submitted>0);
    }
    void direct(const Points& T,const Plane& p,const vector<z>& basis,z cnt){
        int n=basis.size(),r=p.r;
        assert(e==r&&n<31);
        kl::Piv<z> K;
        for(int i=0;i<n;i++)K.add(basis[i],z(1)<<i);
        vector<vector<u>> gens;
        auto move=[&](w g,w a){
            Image im(T,g);
            vector<u> rho;
            bool id=true;
            for(z x:basis){
                z v=0;
                for(int j=0;j<r;j++){
                    w y=applyCols(im.actD,T.part(x,j));
                    for(u m=col(a,r,j);m;m&=m-1)v^=z(y)<<(T.D*bit0(m));
                }
                u b=K.coords(v);id&=(b==(1u<<rho.size()));rho.push_back(b);
            }
            if(!id)gens.push_back(rho);
        };
        for(int i=p.b;i<d;i++)for(int j=0;j<d;j++)if(i!=j)move(eye(d)^(w(1)<<(i+j*d)),eye(r));
        for(auto h:p.chain().second){
            w g=eye(d);
            for(int i=0;i<p.b;i++)g^=w((1u<<i)^col(transpose(h.P,p.b),p.b,i))<<(i*d);
            move(g,h.A);
        }
        vector<bool> seen(1u<<n);
        Family family(r,T.D,basis);
        vector<u> orbit;z count=0;
        for(u i=1;i<seen.size();i++)if(!seen[i]){
            z x=applyCols(basis.data(),i);
            if(!family.full(x))continue;
            orbit.clear();orbit.push_back(i);seen[i]=1;
            for(size_t j=0;j<orbit.size();j++)for(auto& gen:gens){
                u v=applyCols(gen.data(),orbit[j]);if(seen[v])continue;
                seen[v]=1;orbit.push_back(v);
            }
            count+=orbit.size();
            vector<int> q;
            for(int j=0;j<r;j++){
                w y=T.part(x,j);int f=0;
                for(int k=0;k<d;k++){
                    if(y&T.ev[1<<k])f^=xy(k,k);
                    for(int l=k+1;l<d;l++)if(parity(y&T.br[1<<k][l]))f^=xy(k,l);
                }
                q.push_back(f);
            }
            add(q);
        }
        assert(count==cnt);
    }
    void all(){
        double start=omp_get_wtime();
        Points T(d);
        rank2();
        cerr<<d<<" r2 "<<submitted<<" "<<lst.size()<<" "<<omp_get_wtime()-start<<endl;
        int k=max(5,d);ifstream f("work/sp"+to_string(k)+to_string(11-k));
        z expect=0;w o;Plane p;
        while(f>>o>>p){
            if(p.r>e||p.b>d)continue;
            auto basis=T.kernel(p);
            Family F(p.r,T.D,basis);
            if(!F.nonempty())continue;
            F.setup();z c=F.count();assert(c&&p.r>=2);
            plusEq(expect,product(exact(product(6,frame(d,p.b)),o),product(c,gr(T.D-p.r,e-p.r))));
            if(p.r==e)direct(T,p,basis,c);
        }
        assert(f.eof());
        map<int,int> hist;z mass=0;int id=0;
        for(auto& q:lst){
            int t=kl::syzygies(d,q).size();assert(t>=2);hist[t]++;
            w n=kl::aut_order(d,q);
            plusEq(mass,product(exact(gl(d),n),frame(t,2)));
            cout<<++id<<" "<<d<<" "<<t<<" "<<n;
            for(int j:q)cout<<" "<<j;
            cout<<"\n";
        }
        cerr<<d<<" alle "<<submitted<<" "<<lst.size()<<" "<<str(mass)<<" "<<str(expect)<<" "<<omp_get_wtime()-start;
        for(auto [t,n]:hist)cerr<<" "<<t<<"/"<<n;
        cerr<<endl;assert(mass==expect);
    }
};
int main(int argc,char**argv){
    Build b(atoi(argv[1]),3);b.all();
}

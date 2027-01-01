#include "spalten.hpp"
using namespace Alt;
// L projects onto the space spanned by p. Its kernel is K in Z.
// A lift is a map p -> Z/K. Store 2 bits for K (line) and each column.
void lift(const Plane& p,int t,w ord,const vector<Map>& gens,auto output){
    auto canon=[](int k,u a){return k==4?0u:min(a,a^k);};
    auto moveOne=[&](u a,const Map& h){
        int k=t==2?4:act(h.R,2,a&3);
        u b=k==4?0:k;
        for(int i=0;i<p.r;i++){
            u v=0;
            for(u j=col(h.A,p.r,i);j;j&=j-1)v^=(a>>(2*bit0(j)+2))&3;
            b|=canon(k,act(h.R,2,v))<<(2*i+2);
        }
        return b;
    };
    vector<u> seen(1u<<(2*p.r+2));
    vector<Map> perm=gens;
    for(auto& h:perm)h.A=inv(h.A,p.r);
    int total=0;
    for(u a=0;a<seen.size();a++)if(!seen[a]){
        int k=t==2?4:(a&3);
        if((t==1)!=(bool(a&3)))continue;
        Plane q=p;
        bool valid=true;
        for(int i=0;i<q.r;i++){
            u v=(a>>(2*i+2))&3;
            if(canon(k,v)!=v){valid=false;break;}
            q.s[i]=v;
        }
        if(!valid)continue;
        for(int i=0;i<t;i++){
            q.x[q.r]=q.y[q.r]=0;
            q.s[q.r++]=t==2?(1u<<i):u(k);
        }
        vector<u> orb={a};seen[a]=1;
        for(u i=0;i<orb.size();i++)for(auto&h:perm){
            u c=moveOne(orb[i],h);
            if(!seen[c]){seen[c]=1;orb.push_back(c);}
        }
        total+=orb.size();
        if(q.full())output(q,exact(ord,orb.size()));
    }
    assert(total==(t==1?3:1)*(1<<((2-t)*p.r)));
}
int main(int argc,char**argv){
    assert(argc==3);
    int e=atoi(argv[1]),d=atoi(argv[2]);
    vector<Plane> proj(1);
    for(int l=0;l<=e;l++){
        double t=omp_get_wtime();
        int n=0;
        map<array<int,4>,vector<Plane>> next;
        z mass=0;
        for(auto& p:proj){
            auto [ord,H]=p.chain();
            plusEq(mass,exact(product(6,frame(d,p.b)),ord));
            for(int j=0;j<=2&&j+l<=e;j++)if(l+j>=2)
                lift(p,j,ord,H,[&](const Plane& q,w order){cout<<order<<" "<<q<<"\n";n++;});
            if(l==e)continue;
            int b=p.b;
            Gauss<u,18> rows;
            for(int i=0;i<l;i++)rows.add(p.at(i));
            auto try1=[&](u x,u y,int m){
                u val=x|(y<<8);
                if(!val||rows.rem(val)!=val)return;
                Plane q=p;q.x[l]=x;q.y[l]=y;q.r++;q.b=m;
                auto& list=next[q.tag()];
                for(auto& v:list)if(q.equiv(v))return;
                list.push_back(q);
            };
            for(u a=0;a<(1u<<b);a++){
                for(u v=0;v<(1u<<b);v++)try1(a,v,b);
                if(b<d){
                    try1(a,1u<<b,b+1);
                    try1(1u<<b,a,b+1);
                    try1(1u<<b,(1u<<b)|a,b+1);
                }
            }
            if(b+1<d)try1(1u<<b,2u<<b,b+2);
        }
        // Projection to V* x V*: mass without S.
        assert(mass==gr(2*d,l));
        cerr<<"l "<<l<<" reps "<<proj.size()<<" mass "<<str(mass)<<" lifts "<<n<<" seconds "<<omp_get_wtime()-t<<endl;
        proj.clear();for(auto& [key,v]:next)proj.insert(proj.end(),v.begin(),v.end());
    }
}

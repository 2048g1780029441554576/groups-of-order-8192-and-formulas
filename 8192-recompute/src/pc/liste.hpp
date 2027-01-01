#ifdef NDEBUG
#error "Diese Rechnung erfordert aktive Assertions."
#endif
#pragma once
#ifdef GEGEN
#include "zentral.hpp"
#else
#include "system.hpp"
#endif
#include <random>
#include <filesystem>
#include <omp.h>
#include <sys/resource.h>
using Key=pair<int,int>;
using Cl=pair<u64,vector<int>>;
map<Key,vector<Cl>> table;
map<Key,u64> ord;
struct Profile{
    int d,e,h,k;string ref;
    string name()const{return to_string(d)+to_string(e)+to_string(h)+to_string(k);}
};
struct Parent : Input {int t;};
map<Key,vector<Parent>> lists;
vector<Profile> plan;
#include "erganz.hpp"
void read_data(int limit=0){
    ifstream f("work/plan4"); Profile a;
    while(f>>a.d>>a.e>>a.h>>a.k>>a.ref)plan.push_back(a);
    for(const string path:{"work/stabilisatoren.txt"}){
        ifstream g(path);assert(g);
        int n,id,d,z;u64 o;
        while(g>>n>>id>>d>>o>>z){
            vector<Cl> r;u64 mass=0;
            for(int j=0;j<z;j++){
                u64 w;g>>w;vector<int> v(d);for(int& x:v)g>>x;
                assert(g&&w>0&&w<=o-mass);mass+=w;r.emplace_back(w,v);
            }
            assert(mass==o);Key key={n,id};
            if(table.contains(key))assert(ord.at(key)==o);
            else{ord[key]=o;table.emplace(key,move(r));}
        }
        assert(g.eof());
    }
    for(int large=0;large<=(getenv("BIG")!=nullptr);large++){
        ifstream inp(large?"work/eltern.txt":"work/klein.txt");assert(inp);
        string line;int nr=0;Key last{0,0};
        while(getline(inp,line)){
            Parent p;istringstream s(line);
            if(large){p.order=9;s>>p.id>>p.d>>p.t;}
            else s>>p.order>>p.id>>p.d;
            Key key={p.order,p.id};assert(s&&key>last);last=key;
            int x;while(s>>x)p.q.push_back(x);
            int e=p.q.size();assert(e+p.d==p.order);
            if(p.d<3||p.d>7||e<2)continue;
            assert(e*(p.d+1)<32);
#ifdef GEGEN
            int t=pc_kernel(p).size();
#else
            int t=syzygies(p.d,p.q).size();
#endif
            if(large)assert(p.t==t);
            p.t=t;if(t<2)continue;
            assert(t<=15);
            lists[{p.d,e}].push_back(move(p));
            if(limit&&++nr==limit)break;
        }
    }
    #include "mehr.hpp"
}
u64 gaussian(int t,int h){
    if(t<h)return 0;
    U z=1;
    for(int i=1;i<=h;i++){
        z*=one(t-h+i)-1;
        assert(z%(one(i)-1)==0);z/=one(i)-1;
    }
    assert(!(z>>64));return u64(z);
}
struct Slice{const Parent* in;u64 start,end;};
vector<Slice> slices(const Profile& a,u64 step){
    vector<Slice> tasks;
    for(auto& p:lists.at({a.d,a.e})){
        u64 count=gaussian(p.t,a.h);
        for(u64 i=0;i<count;i+=step)tasks.push_back({&p,i,min(count,i+step)});
    }
    return tasks;
}
void inventory(){
    for(const Profile& a:plan){
        map<int,pair<u64,u64>> hist;u64 np=0,num=0,mx=0;
        for(auto& p:lists.at({a.d,a.e}))if(p.t>=a.h){
            auto& [n,w]=hist[p.t];n++;np++;
            u64 z=gaussian(p.t,a.h);w+=z;num+=z;mx=max(mx,z);
        }
        cout<<a.name()<<" "<<np<<" "<<num<<" "<<mx;
        for(auto [t,r]:hist)cout<<" "<<t<<"/"<<r.first<<"/"<<r.second;
        cout<<"\n";
    }
}

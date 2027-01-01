#pragma once
#include "zentral.hpp"
#include <random>
#include <filesystem>
#include <omp.h>
#include <sys/resource.h>
using Key=pair<int,int>;
using Cl=pair<u64,vector<int>>;
map<Key,vector<Cl>> table;
map<Key,u64> ord;
struct Profile{
    int d,e,h;string ref;
    string name()const{return to_string(d)+to_string(e)+to_string(h);}
};
struct Parent : Input {int t;};
map<Key,vector<Parent>> lists;
vector<Profile> plan;
void read_data(int limit=0){
    ifstream f("work/k3_plan"); Profile a;
    while(f>>a.d>>a.e>>a.h>>a.ref)plan.push_back(a);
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
    for(int large=0;large<=1;large++){
        ifstream inp(large?"work/eltern.txt":"work/klein.txt");assert(inp);
        string line;int nr=0;Key last{0,0};
        while(getline(inp,line)){
            Parent p;istringstream s(line);
            if(large){p.order=9;s>>p.id>>p.d>>p.t;}
            else s>>p.order>>p.id>>p.d;
            Key key={p.order,p.id};assert(s&&key>last);last=key;
            int x;while(s>>x)p.q.push_back(x);
            int e=p.q.size();assert(e+p.d==p.order);
            if(p.d<2||p.d>7||e<2)continue;
            assert(e*(p.d+1)<32);
            int t=pc_kernel(p).size();
            if(large)assert(p.t==t);
            p.t=t;if(t<2)continue;
            assert(t<=15);
            lists[{p.d,e}].push_back(move(p));
            if(limit&&++nr==limit)break;
        }
    }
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

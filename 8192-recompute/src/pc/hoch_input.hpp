#define MITORD
#pragma once
#include "modell.hpp"
#include <omp.h>
#include <random>
#include <filesystem>
#include <sys/resource.h>
using Key=pair<int,int>;
using Cl=pair<u64,vector<int>>;
map<Key,vector<Cl>> table;
map<Key,u64> ord;
struct Profile{
    string name,ref;
    int d,e,c,n;
    Profile(string s,string v):name(s),ref(v),d(s[0]-'0'),e(s[1]-'0'),c(s.size()),n(0){
        for(char x:s)n+=x-'0';
        assert(n<=13&&c>=4);
    }
};
struct Parent : Input {int t;u64 orderGL;};
map<Key,vector<Parent>> lists;
vector<Profile> plan;
void read_data(){
    ifstream f("work/plan");string s0,r0;
    while(f>>s0>>r0)plan.emplace_back(s0,r0);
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
        string line;Key last{0,0};
        while(getline(inp,line)){
            Parent p;istringstream s(line);
            if(large){p.order=9;s>>p.id>>p.d>>p.t;}else s>>p.order>>p.id>>p.d;
            Key key={p.order,p.id};assert(s&&key>last);last=key;
            int x;while(s>>x)p.q.push_back(x);
            int e=p.q.size();assert(e+p.d==p.order);
            if(p.d<2||p.d>7||e<2)continue;
            assert(e*(p.d+1)<32);
            int t=syzygies(p.d,p.q).size();
            if(large){assert(p.t==t);}p.t=t;if(!t)continue; p.orderGL=aut_order(p.d,p.q);
            assert(t<=15);
            lists[{p.d,e}].push_back(move(p));
        }
    }
    #include "mehr.hpp"
}

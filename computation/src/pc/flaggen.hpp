#pragma once
#include <unordered_set>
// Flaggen in einer Zweiergruppe von Syzygien. Der Rückzug ist kontravariant.
struct FG{
    Matrix g;
    u32 s[16]{};
    u32 operator()(u32 x)const{return app(s,x);}
};
struct Flags{
    Task task;
    int d,t;
    u32 N;
    u64 order,mass=0;
    vector<FG> gen;
    FG id;
    FG lift(const Matrix& g)const{
        vector<int> v(g.col,g.col+d);
        auto a=task.b.make(v,1);FG h{g};copy_n(a.sy,t,h.s);return h;
    }
    FG compose(const FG& a,const FG& b)const{
        FG r;
        for(int i=0;i<d;i++)r.g.col[i]=a.g(b.g.col[i]);
        for(int i=0;i<t;i++)r.s[i]=b(a.s[i]);
        return r;
    }
    u64 code(const FG& h)const{
        u64 x=0;for(int i=0;i<d;i++)x=(x<<d)|h.g.col[i];return x;
    }
    Flags(const Parent& p,u64 n):d(p.d),t(p.t),N(unit(t)),order(n){
        task.b.init(p,2);task.k=1;task.full=true;task.st.order=n;
        assert(task.b.t==t&&d<=7);
        for(int i=0;i<d;i++)id.g.col[i]=unit(i);
        for(int i=0;i<t;i++)id.s[i]=unit(i);
        for(auto& q:aut_matrices(d,p.q,true)){
            Matrix g;copy_n(q.data(),d,g.col);gen.push_back(lift(g));
        }
    }
    U run(){
        vector<FG> tr(N),back(N);
        vector<u32> root(N),vrep(N);
        for(u32 u=1;u<N;u++)if(!root[u]){
            vector<u32> orb{u};root[u]=u;tr[u]=back[u]=id;
            for(size_t j=0;j<orb.size();j++)for(auto& a:gen){
                auto x=orb[j],y=a(x);
                if(root[y]){assert(root[y]==u);continue;}
                root[y]=u;orb.push_back(y);
                tr[y]=compose(tr[x],a);back[y]=lift(tr[y].g.inverse(d));assert(back[y](y)==u);
            }
            assert(order%orb.size()==0);
            auto sz=order/orb.size();
            vector<FG> H{id},gens;
            unordered_set<u64> seen{code(id)};
            for(auto x:orb){
                if(H.size()==sz)break;
                for(auto& a:gen){
                    auto g=compose(compose(tr[x],a),back[a(x)]);
                    assert(g(u)==u);if(seen.contains(code(g)))continue;
                    gens.push_back(g);
                    for(size_t j=0;j<H.size();j++)for(auto& b:gens){
                        auto y=compose(H[j],b);
                        if(seen.insert(code(y)).second)H.push_back(y);
                    }
                    assert(H.size()<=sz);
                }
            }
            assert(H.size()==sz);
            fill(vrep.begin(),vrep.end(),0);
            for(u32 v=1;v<N;v++){
                if(v==u||vrep[v])continue;
                for(auto& h:H){auto x=h(v);vrep[x]=vrep[x^u]=v;}
                // Ist eine der drei möglichen Markierungen früher vertreten?
                bool earlier=false;
                for(auto w:{v,u^v}){
                    if(!root[w])continue;
                    auto y=vrep[back[w](u)];
                    if(root[w]<u||(root[w]==u&&y&&y<v))earlier=true;
                }
                if(earlier)continue;
                task.elem.clear();
                for(auto w:{u,v,u^v})if(root[w]==u){
                    auto y=back[w](w==u?v:u);
                    if(vrep[y]!=v)continue;
                    for(auto& h:H)if(h(y)==v||h(y)==(u^v)){
                        auto q=compose(back[w],h);
                        vector<int> m(q.g.col,q.g.col+d);
                        auto a=task.b.make(m,1);
                        assert(equal(q.s,q.s+t,a.sy));
                        task.elem.push_back(a);
                    }
                }
                auto r=task.elem.size();
                assert(r&&order%r==0);mass+=order/r;
                u32 row[2]={u,v};
                task.visit(row);
            }
        }
        assert(mass==gaussian(t,2)&&task.st.sum%order==0);
        return task.st.sum/order;
    }
};
#ifdef WORT
bool flags(const Parent& p,u64 o){return p.t>=5&&o>=32&&(p.d<=5||o<=65536||p.t>=9);}
#else
bool flags(const Parent& p,u64 o){return p.t>=5&&o>=32;}
#endif
U planes(const Parent& p,u64 o){
    auto start=omp_get_wtime();Flags f(p,o);U x=f.run();
    if(omp_get_wtime()-start>2)cerr<<"Flaggen "<<p.id<<" "<<p.t<<" "<<o<<" "<<f.task.st.count<<" "<<decimal(x)<<" "<<omp_get_wtime()-start<<endl;
    return x;
}

#pragma once
#include "paare.hpp"
// Rekursive Aufzählung mit jeweils größter verbleibender Leitstelle.
// Start und Ende sind Indizes für die Stückprotokolle.
template<class Callback> void subspaces(int t,int h,u64 start,u64 end,u64 stride,Callback visit){
    assert(t<32&&h<=5);
    u32 row[6];u64 pos=0;
    auto rec=[&](auto& self,int col,int depth,u32 free)->void{
        if(start>=end)return;
        if(depth==h){if(pos++==start){visit(row);start+=stride;} return;}
        int rem=h-depth;
        if(col>rem){
            u64 block=gaussian(col-1,rem)<<(__builtin_popcount(free)*rem+rem);
            if(pos+block<=start)pos+=block;
            else self(self,col-1,depth,free|bit(col-1));
        }
        // Die Aufzählung startet an der niedrigsten Stelle. Die bisher
        // freien Spalten sind daher für alle folgenden höheren Pivots frei.
        u64 block=gaussian(col-1,rem-1)<<(__builtin_popcount(free)*(rem-1));
        if(!block)return;
        for(u32 f=free;;f=(f-1)&free){
            if(pos+block<=start)pos+=block;
            else{
                row[depth]=bit(col-1)|f;
                self(self,col-1,depth+1,free);
            }
            if(!f||start>=end)break;
        }
    };
    rec(rec,t,0,0);assert(start>=end);
}
// Die T-Basis ist nach absteigender Leitstelle geordnet. Die Reihen der
// aufgezählten Matrix bekommen die umgekehrte Reihenfolge.
inline int compare_space(const u32* row,u32* img,int n,u32* columns,bool all){
    bool stable=true;
    for(int i=0;i<n;i++){
        u32 v=img[i];
        for(int j=0;j<n;j++)if(v&bit(high(row[j]))){
            v^=row[j];columns[j]|=bit(i);
        }
        if(v){stable=false;break;}
    }
    if(stable)return 0;
    if(!all)return 1;
    for(int i=0;i<n;i++){
        int p=i;for(int j=i+1;j<n;j++)if(img[j]>img[p])p=j;
        swap(img[i],img[p]);u32 b=bit(high(img[i]));
        for(int j=0;j<n;j++)if(j!=i&&(img[j]&b))img[j]^=img[i];
    }
    for(int i=0;i<n;i++)if(img[i]!=row[i])return img[i]<row[i]?-1:1;
    abort();
}
struct Movement{
    Maps m;
    u32 pullback[16];
};
struct Task{
    Stats st;
    int d,e,h,k,t,nf;
    vector<u32> basis;
    vector<Movement> group;
    vector<Maps> lower,upper;
    optional<Central> p;
    bool all;
    void init(const Parent& in,int he,int ke){
        p.emplace(in);
        d=in.d;e=in.q.size();h=he;k=ke;t=in.t;nf=e*(e-1)/2;
        basis=p->lower();assert(int(basis.size())==t);
        Key key={in.order,in.id};auto it=table.find(key);
        st.order=aut_order(d,in.q);
        all=it==table.end()||st.order<=1600;
        auto add=[&](const vector<int>& g,u64 weight){
            Movement a{};auto& m=a.m;m.mult=weight;
            copy(g.begin(),g.end(),m.G);
            auto quad=[&](u32 x){
                u32 w=0;
                for(int l=0;l<p->D;l++)if((x&bit(p->u[l]))&&(x&bit(p->v[l])))
                    w^=p->rel[p->v[l]][p->u[l]].word;
                return w>>d;
            };
            u32 dom[8]={},cod[8]={};int rank=0;
            for(int l=0;l<p->D;l++){
                u32 x=p->rel[p->v[l]][p->u[l]].word>>d;
                u32 i=m.G[p->u[l]],j=m.G[p->v[l]];
                u32 y=i==j?quad(i):quad(i)^quad(j)^quad(i^j);
                while(x&&dom[high(x)]){int s=high(x);x^=dom[s];y^=cod[s];}
                if(x){int s=high(x);dom[s]=x;cod[s]=y;rank++;}
                else assert(!y);
            }
            assert(rank==e);
            for(int j=0;j<e;j++)m.H[j]=cod[j]^lin(m.H,dom[j]^bit(j));
            for(int i=0;i<t;i++)a.pullback[i]=induced(m.G,m.H,e,basis[i]);
            group.push_back(a);
        };
        if(all){
            auto el=aut_matrices(d,in.q,false);assert(el.size()==st.order);
            if(el.size()>16){mt19937 rng(in.id);shuffle(el.begin(),el.end(),rng);}
            for(auto& g:el)add(g,1);
        }else{
            assert(ord.at(key)==st.order);
            for(auto& [w,g]:it->second)add(g,w);
        }
    }
    u32 induced(const u32* G,const u32* H,int dim,u32 x)const{
        u32 out=0;
        for(int i=0;i<dim;i++){
            u32 t0=0;
            LOOP(a,H[i])t0^=x>>(low(a)*(d+1));
            out|=(pull(G,d,t0)|(t0&bit(d)))<<(i*(d+1));
        }
        return out;
    }
    void visit(const u32* r){
        st.count++;u32 rows[5];
        for(int i=0;i<h;i++)rows[i]=lin(basis.data(),r[h-1-i]);
        lower.clear();
        for(auto& a:group){
            u32 img[5],z[5]={};
            for(int i=0;i<h;i++)img[i]=lin(a.pullback,r[h-1-i]);
            int c=compare_space(rows,img,h,z,all);
            if(c<0)return;
            if(!c){
                auto m=a.m;copy_n(z,h,m.R);lower.push_back(m);
            }
        }
        assert(!lower.empty()); st.lower++;
        auto t4=p->upper(rows,h,k);int nt=t4.size();
        st.maxK=max(st.maxK,nt);
        if(nt<k)return;
        subspaces(nt,k,0,gaussian(nt,k),1,[&](auto rr){
            u32 top[4],chi[4];
            for(int i=0;i<k;i++){top[i]=lin(t4.data(),rr[k-1-i]);chi[i]=top[i]>>nf;}
            upper.clear();
            for(auto m:lower){
                u32 y[4];
                for(int i=0;i<k;i++)y[i]=induced(m.G,m.R,h,chi[i]);
                int cmp=compare_space(chi,y,k,m.Q,all);
                if(cmp<0)return;
                if(!cmp)upper.push_back(m);
            }
            assert(!upper.empty());st.upper++;
            Automorphisms au(*p,rows,top,h,k);
            if(!au.valid())return;
            st.admit++;U val=0;
            for(auto& g:upper){
                increment(val,au.evaluate(g,st),g.mult);st.fix++;
            }
            if(all){
                assert(st.order%upper.size()==0);
                assert(val%upper.size()==0);
                assert(!__builtin_mul_overflow(val/upper.size(),U(st.order),&val));
            }
            increment(st.sum,val);
        });
    }
};

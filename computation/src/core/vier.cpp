#include "k3_basis.hpp"
// GL(4) wirkt auf dem Dual des Quadrikenraums. Kennung aus der reduzierten Basis.
struct Weg {u32 g;uint16_t im[1024];};
vector<Weg> gruppe;
int index4[4][4];
void prepare4(){
    int l=0;
    for(int i=0;i<4;i++)index4[i][i]=l++;
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)index4[i][j]=index4[j][i]=l++;
    gruppe.reserve(20160);
    for(u32 g=0;g<65536;g++){
        SpanK<u32> s;u32 a[4]{};
        for(int i=0;i<4;i++)s.add(a[i]=(g>>(4*i))&15);
        if(s.r<4)continue;
        u32 row[10]{};
        for(int i=0;i<4;i++)for(int j=i;j<4;j++)EACH(r,a[i])EACH(t,a[j])
            row[index4[lo(r)][lo(t)]]^=b1(index4[i][j]);
        auto& m=gruppe.emplace_back();m.g=g;m.im[0]=0;
        for(int i=1;i<1024;i++)m.im[i]=m.im[i&(i-1)]^row[lo(u32(i))];
    }
    assert(gruppe.size()==gl(4));
}
struct Ranking {
    int k;u32 off[1024]{},total=0;
    Ranking(int r):k(r){
        for(u32 p=1;p<1024;p++)if(pop(p)==k){
            int n=0;EACH(x,p)n+=pop((1024-2*(x&-x))&~p);
            off[p]=total;total+=b1(n);
        }
    }
    u32 id(const u32* r)const{
        u32 p=0;for(int i=0;i<k;i++)p|=r[i]&-r[i];
        u32 code=0;
        for(int i=k-1;i>=0;i--){
            u32 mask=(1024-2*(r[i]&-r[i]))&~p;
            code=(code<<pop(mask))|_pext_u32(r[i],mask);
        }
        return off[p]+code;
    }
    u32 move(const u32* r,const Weg& g)const{
        u32 a[4]{};
        for(int i=0;i<k;i++)a[i]=g.im[r[i]];
        for(int j=0;j<k;j++){
            int u=j;
            for(int i=j+1;i<k;i++)if(lo(a[i])<lo(a[u]))u=i;
            swap(a[j],a[u]);
            u32 piv=a[j]&-a[j];
            for(int i=0;i<k;i++)if(i!=j&&(a[i]&piv))a[i]^=a[j];
        }
        return id(a);
    }
};
int main(int argc,char** argv){
    assert(argc>=2);
    int e=stoi(argv[1]),k=10-e,cap=argc>2?stoi(argv[2]):0;
    assert(e==6||e==7);
    prepare4();Ranking q(k);vector<bool> used(q.total);
    unsigned long long mass=0;int id=0;u32 cnt=0;
    spaces(10,k,[&](const u32* r){
        u32 code=q.id(r);assert(code==cnt++);
        if(used[code])return;
        SpanK<u32> s;for(int j=0;j<k;j++)s.add(r[j]);
        vector<u32> stab;int found=0;
        for(auto& g:gruppe){
            u32 c=q.move(r,g);assert(c>=code&&c<q.total);
            if(!used[c]){used[c]=true;found++;}
            if(c==code)stab.push_back(g.g);
        }
        assert(stab.size()*found==gl(4));mass+=found;
        cout<<++id<<" "<<stab.size();
        for(auto x:s.kernel(10))cout<<" "<<x;
        for(u32 g:stab)for(int j=0;j<4;j++){
            u32 u=0;for(int l=0;l<4;l++)u|=((g>>(4*l+j))&1)<<l;
            cout<<" "<<u;
        }
        cout<<"\n";
        if(cap&&id==cap){cerr<<"Probe "<<id<<" "<<mass<<" / "<<q.total<<endl;exit(0);}
    });
    assert(mass==q.total && cnt==q.total);cerr<<"e "<<e<<" Bahnen "<<id<<" Masse "<<mass<<endl;
}

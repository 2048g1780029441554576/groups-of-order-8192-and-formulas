// Class-two parents. First enumerate the alternating parts, then the
// intersection with squares, then the affine space of all sections.
#include "quadrics.hpp"
#include <fstream>
#include <numeric>
#include <set>
#include <omp.h>
using Rows=vector<int>;
using Mat=array<int,7>;
int d,N,M;
int bit(int x){return __builtin_ctz(x);}
int pull(const Mat& g,int x){
    int y=0;
    for(int i=0;i<d;i++)y|=__builtin_parity(g[i]&x)<<i;
    return y;
}
int applyVec(const Mat& g,int v){
    int y=0;
    for(;v;v&=v-1)y^=g[bit(v)];
    return y;
}
int transform(const Mat& g,int f){
    int out=0;
    for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)if(f>>(mon[i][j]-d)&1){
        int x=pull(g,1<<i),y=pull(g,1<<j);
        for(int a=x;a;a&=a-1)for(int b=y;b;b&=b-1)out^=1<<mon[bit(a)][bit(b)];
    }
    return out;
}
u64 gl(int n){
    u64 v=1;
    for(int i=0;i<n;i++)v*=(1<<n)-(1<<i);
    return v;
}
U choose(int n,int k){
    U a=1;
    for(int i=1;i<=k;i++){
        assert(!__builtin_mul_overflow(a,U((1<< (n-k+i))-1),&a));
        assert(a%((1<<i)-1)==0);a/=(1<<i)-1;
    }
    return a;
}
string decimal(U n){return n?decimal(n/10)+char('0'+n%10):"";}

// Linear coordinates relative to the given basis and a fixed complement.
struct Split {
    int r,m;
    int base[28]{},coord[28]{},lift[28]{};
    Split(const Rows& a,int n):r(a.size()),m(0){
        auto put=[&](int x,int c){
            while(x){
                int j=bit(x);
                if(!base[j]){base[j]=x;coord[j]=c;return true;}
                x^=base[j];c^=coord[j];
            }
            return false;
        };
        for(int i=0;i<r;i++)assert(put(a[i],1<<i));
        for(int i=0;i<n;i++)if(put(1<<i,1<<(r+m)))lift[m++]=1<<i;
        assert(r+m==n);
    }
    int coords(int x)const{
        int v=0;
        while(x){int i=bit(x);assert(base[i]);x^=base[i];v^=coord[i];}
        return v;
    }
    int section(int x)const{
        int y=0;for(;x;x&=x-1)y^=lift[bit(x)];return y;
    }
};

// A tuple of alternating forms is the bilinear map B into its dual
// coefficient space. A marked space of squares is specified by its kernel.
struct Polar {
    Rows forms;
    unsigned char B[128][128]{};
    u64 color[128]{};
    bool outside[128]{};
    vector<u64> signature;
    Polar(const Rows& a,const Rows& squares={}):forms(a){
        for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)
            for(int k=0;k<int(a.size());k++)if(a[k]>>(mon[i][j]-d)&1)
                B[1<<i][1<<j]=B[1<<j][1<<i]|=1<<k;
        for(int x=1;x<N;x++)for(int y=1;y<N;y++)
            if(x&(x-1))B[x][y]=B[x&(x-1)][y]^B[x&-x][y];
            else if(y&(y-1))B[x][y]=B[x][y&(y-1)]^B[x][y&-y];
        int c[128]={};
        for(int x=1;x<N;x++){
            for(int y=0;y<N;y++)c[x]+=!B[x][y];
            for(int f:squares)if(__builtin_parity(x&f)){outside[x]=true;c[x]+=256;break;}
        }
        for(int x=1;x<N;x++){
            u64 h=c[x];
            for(int y=1;y<N;y++)if(!B[x][y])h+=0xd6e8feb86659fd93ULL>>(c[y]%53);
            signature.push_back(color[x]=h);
        }
        sort(signature.begin(),signature.end());
    }
};
struct Group {u64 order=1; vector<Mat> gens;};
struct Search{
    const Polar &a,&b;
    int src[7],dest[7],span[128]{},inv[128]{},cand[7][128],len[7]{};
    bool used[128]{true};
    int image[64]{},code[7][7]{};
    Search(const Polar& A,const Polar& B):a(A),b(B){
        int size[128]{},idx[64],pre[64]{},r=1;
        fill_n(idx,64,-1);idx[0]=0;
        for(int x=1;x<N;x++)for(int y=1;y<N;y++)size[x]+=a.color[x]==b.color[y];
        for(int i=0;i<d;i++){
            int x=0;
            for(int y=1;y<N;y++)if(!used[y]&&(!x||size[y]<size[x]))x=y;
            src[i]=x;
            for(int y=1;y<N;y++)if(a.color[x]==b.color[y])cand[i][len[i]++]=y;
            for(int j=0;j<i;j++){
                int v=a.B[x][src[j]];
                if(idx[v]!=-1)code[i][j]=idx[v];
                else{
                    code[i][j]=64+r;
                    for(int l=0;l<r;l++)idx[pre[l+r]=pre[l]^v]=l+r;
                    r*=2;
                }
            }
            for(int j=0;j<(1<<i);j++)used[span[j+(1<<i)]=span[j]^x]=true;
        }
        assert(r==(1<<a.forms.size()));
        for(int j=0;j<N;j++)inv[span[j]]=j;
        fill(used+1,used+N,false);
    }
    bool assign(int i,int y){
        for(int j=0;j<i;j++){
            if(a.color[src[i]^src[j]]!=b.color[y^dest[j]])return false;
            int v=b.B[y][dest[j]],c=code[i][j];
            if(c<64){if(image[c]!=v)return false;}
            else{
                c-=64;
                for(int l=0;l<c;l++)if(image[l]==v)return false;
                for(int l=0;l<c;l++)image[l+c]=image[l]^v;
            }
        }
        for(int j=0;j<(1<<i);j++){
            int z=span[j]^y;
            span[j+(1<<i)]=z;
        }
        // Checking all vectors of the new coset also enforces the marking.
        for(int j=0;j<(1<<i);j++){
            int x=src[i];
            for(int m=j;m;m&=m-1)x^=src[bit(m)];
            int z=span[j+(1<<i)];
            if(a.outside[x]!=b.outside[z]||a.color[x]!=b.color[z])return false;
        }
        for(int j=1<<i;j<(2<<i);j++)used[span[j]]=true;
        dest[i]=y;return true;
    }
    bool visit(int i){
        if(i==d)return true;
        for(int j=0;j<len[i];j++){
            int y=cand[i][j];
            if(used[y]||!assign(i,y))continue;
            bool ok=visit(i+1);
            for(int k=1<<i;k<(2<<i);k++)used[span[k]]=false;
            if(ok)return true;
        }
        return false;
    }
    Group stabilizer(){
        Group result;
        for(int i=d-1;i>=0;i--){
            fill(used+1,used+N,false);
            for(int j=0;j<i;j++)assert(assign(j,src[j]));
            bool taken[128]{};Rows orbit{src[i]};taken[src[i]]=true;
            for(int j=0;j<len[i];j++){
                int y=cand[i][j];
                if(taken[y]||used[y]||!assign(i,y))continue;
                bool ok=visit(i+1);
                for(int k=1<<i;k<(2<<i);k++)used[span[k]]=false;
                if(!ok)continue;
                Mat g{};
                for(int l=0;l<d;l++)g[l]=span[inv[1<<l]];
                result.gens.push_back(g);
                for(size_t h=0;h<orbit.size();h++)for(auto& u:result.gens){
                    int z=applyVec(u,orbit[h]);
                    if(!taken[z]){taken[z]=true;orbit.push_back(z);}
                }
                assert(taken[y]);
            }
            result.order*=orbit.size();
        }
        return result;
    }
};

// The affine permutations are tabulated on two half-words.
struct Perm {
    int shift,mask;
    Rows left,right;
    Perm(int n,const Rows& col,int c):shift(n/2),mask((1<<shift)-1),left(1<<shift),right(1<<(n-shift)){
        assert(n<=21);
        left[0]=c;
        for(int j=1;j<=mask;j++)left[j]=left[j&(j-1)]^col[bit(j)];
        for(int j=1;j<int(right.size());j++)right[j]=right[j&(j-1)]^col[shift+bit(j)];
    }
    int operator()(int x)const{return left[x&mask]^right[x>>shift];}
};
template<class F> void orbits(int n,const vector<Perm>& generators,F consume){
    vector<unsigned char> used(1<<n);Rows queue;
    for(int i=0;i<(1<<n);i++)if(!used[i]){
        queue.clear();queue.push_back(i);used[i]=1;
        for(size_t j=0;j<queue.size();j++)for(auto& g:generators){
            int x=g(queue[j]);
            if(!used[x]){used[x]=1;queue.push_back(x);}
        }
        consume(i,queue.size());
    }
}
struct Alt {Rows a;Group group;};
vector<Alt> nextRank(const vector<Alt>& prev,int r){
    vector<Alt> out;
    vector<Polar> seen;
    U mass=0,target=choose(M,r);
    for(auto& [a,G]:prev){
        if(mass==target)break;
        Split S(a,M);
        vector<Perm> perms;
        for(auto& g:G.gens){
            Rows col;
            for(int i=0;i<S.m;i++)col.push_back(S.coords(transform(g,S.lift[i])>>d)>>S.r);
            perms.emplace_back(S.m,col,0);
        }
        auto accept=[&](int x,int){
            if(!x||mass==target)return;
            Rows b=a;b.push_back(S.section(x));
            Polar p(b);
            for(auto& q:seen)if(p.signature==q.signature&&Search(p,q).visit(0))return;
            auto H=Search(p,p).stabilizer();
            assert(gl(d)%H.order==0);mass+=gl(d)/H.order;
            out.push_back({b,move(H)});seen.push_back(move(p));
        };
        if(r==1){
            // Alternating forms are classified by their even rank.
            int z=0;
            for(int i=0;i+1<d;i+=2){z|=1<<(mon[i][i+1]-d);accept(z,1);}
        }else orbits(S.m,perms,accept);
    }
    assert(mass==target);return out;
}
Rows reduced(Rows a){
    for(int i=0;i<int(a.size());i++){
        auto t=max_element(a.begin()+i,a.end());assert(*t);swap(*t,a[i]);
        int p=31-__builtin_clz(a[i]);
        for(int j=0;j<int(a.size());j++)if(i!=j&&(a[j]>>p&1))a[j]^=a[i];
    }
    return a;
}
vector<Rows> subspaces(int n,int k){
    vector<Rows> out;
    if(!k){out.emplace_back();return out;}
    for(int p=1;p<(1<<n);p++)if(__builtin_popcount(p)==k){
        vector<Rows> tmp(1);
        for(int z=p;z;z&=z-1){
            int u=z&-z,mask=((1<<n)-2*u)&~p;
            vector<Rows> v;
            for(int y=mask;;y=(y-1)&mask){
                for(auto row:tmp){row.push_back(u|y);v.push_back(move(row));}
                if(!y)break;
            }
            tmp=move(v);
        }
        for(auto& row:tmp)out.push_back(reduced(row));
    }
    assert(out.size()==choose(n,k));return out;
}

#include "rank.hpp"
struct Job {
    Rows a,l;
    Group group;
    U mass=0;
    int count=0;
    vector<pair<Rows,u64>> result;
    void run(){
        int r=a.size(),e=r+l.size();
        Split A(a,M),L(l,d);
        vector<Perm> perms;
        for(auto& g:group.gens){
            for(int f:l)assert((L.coords(pull(g,f))>>L.r)==0);
            // If A pulls back to H A + C, the new section is
            // H^{-1}(C + pull(section)) modulo the marked squares.
            int row[7]{},corr[7]{};
            for(int i=0;i<r;i++){
                int y=transform(g,a[i]);
                row[i]=A.coords(y>>d);assert(row[i]<(1<<r));
                corr[i]=y&(N-1);
            }
            int inv[7]{};
            for(int i=0;i<r;i++)inv[i]=1<<i;
            for(int i=0;i<r;i++){
                int k=i;while(k<r&&!(row[k]>>i&1))k++;assert(k<r);
                swap(row[i],row[k]);swap(inv[i],inv[k]);
                for(int j=0;j<r;j++)if(j!=i&&(row[j]>>i&1)){
                    row[j]^=row[i];inv[j]^=inv[i];
                }
            }
            Rows col;int c=0;
            for(int j=0;j<r;j++){
                int w=0;
                for(int i=0;i<r;i++)if(inv[i]>>j&1)w|=1<<(L.m*i);
                c^=w*(L.coords(corr[j])>>L.r);
                for(int i=0;i<L.m;i++)col.push_back(w*(L.coords(pull(g,L.lift[i]))>>L.r));
            }
            perms.emplace_back(r*L.m,col,c);
        }
        RankTest test(a,l,L);
        orbits(r*L.m,perms,[&](int x,u64 size){
            assert(size&&group.order%size==0);
            u64 stab=group.order/size;assert(gl(d)%stab==0);
            assert(!__builtin_add_overflow(mass,U(gl(d)/stab),&mass));count++;
            int t=test.nullity(x);
            if(t<(d+e==9?2:1))return;
            Rows q=l;
            for(int i=0;i<r;i++){
                q.push_back((a[i]<<d)|L.section(x&((1<<L.m)-1)));x>>=L.m;
            }
            assert(t==int(syzygies(d,q).size()));
            q.push_back(t);result.emplace_back(move(q),stab);
        });
    }
};
void generate(int e,const vector<vector<Alt>>& alt,ostream& out){
    double begin=omp_get_wtime();
    vector<Job> jobs;
    for(int r=max(0,e-d);r<=min(e,M);r++){
        auto sub=subspaces(d,e-r);
        for(auto& [a,G]:alt[r]){
            set<Rows> seen;
            for(auto& l:sub)if(seen.insert(l).second){
                vector<Rows> orbit{l};
                for(size_t j=0;j<orbit.size();j++)for(auto& g:G.gens){
                    Rows y=orbit[j];for(auto& x:y)x=pull(g,x);
                    y=reduced(y);if(seen.insert(y).second)orbit.push_back(move(y));
                }
                Group H;
                if(orbit.size()==1)H=G;
                else{Polar p(a,l);H=Search(p,p).stabilizer();}
                assert(orbit.size()*H.order==G.order);
                jobs.push_back({a,l,move(H)});
            }
            assert(seen.size()==sub.size());
        }
    }
    #pragma omp parallel for schedule(dynamic)
    for(size_t i=0;i<jobs.size();i++)jobs[i].run();
    U mass=0;int count=0,id=0;
    for(auto& job:jobs){
        assert(!__builtin_add_overflow(mass,job.mass,&mass));count+=job.count;
        for(auto& [row,order]:job.result){
            out<<++id<<' '<<d<<' '<<row.back()<<' '<<order;
            for(int j=0;j<e;j++)out<<' '<<row[j];
            out<<'\n';
        }
    }
    assert(mass==choose(M+d,e));
    cerr<<d<<" "<<e<<" "<<jobs.size()<<" "<<count<<" "<<id<<" "<<decimal(mass)<<" "<<omp_get_wtime()-begin<<"\n";
}

int main(int argc,char** argv){
    cerr.precision(12);assert(argc==2);d=atoi(argv[1]);assert(2<=d&&d<=7);

    N=1<<d;M=d*(d-1)/2;prepare(d);
    vector<vector<Alt>> alt(1);
    Polar p({});alt[0].push_back({{},Search(p,p).stabilizer()});
    assert(alt[0][0].group.order==gl(d));
    int limit=min(M+d,9-d);
    double begin=omp_get_wtime();
    for(int r=1;r<=min(M,limit);r++){
        alt.push_back(nextRank(alt.back(),r));
        cerr<<"polar "<<d<<" "<<r<<" "<<alt.back().size()<<" "<<omp_get_wtime()-begin<<"\n";
    }
    for(int e=2;e<=limit;e++){
        ofstream file("work/p"+to_string(d)+to_string(e));
        generate(e,alt,file);file.close();assert(file);
    }
}

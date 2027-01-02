// class 3. Rangmomente auf Quotienten statt Summation über freie Quadriktupel.
// Klassen und Blockkompression aus drei/e_base.hpp, eigene Grundgleichung und Summe.
#include "e_base.hpp"
#include <bitset>
#include "ganz.hpp"
using Eq=Gauss<z,96>;
using Sub=Gauss<w,56>;
using Mat=array<w,56>;
using Raw=bitset<160>;
struct Typ{w aut;vector<int> b;};
vector<Typ> typen[8];
void modules(){
    typen[0].push_back({1,{}});
    ifstream f("work/module");
    int n,m;w a;
    while(f>>n>>a>>m){
        Typ t{a,{}};
        for(int i=0;i<m;i++){
            int p,l;f>>p>>l;
            for(int j=0;j<l;j++){int k;f>>k;assert(f);t.b.push_back(p*16+k);}
        }
        typen[n].push_back(move(t));
    }
    assert(f.eof());
}
struct Support {
    int d,e,r,b,D=0,n=0;char kind;
    int m[10][10]{},a[56]{},c[56]{};
    z q[6][56]{}; // jeder Koeffizient als Linearform in den Lösungsparametern
    Sub J;
    Support(int d0,int e0,int r0,char tag):d(d0),e(e0),r(r0),b(r-(tag=='P')),kind(tag){
        auto put=[&](int i,int j){a[D]=i;c[D]=j;m[i][j]=m[j][i]=D++;};
        for(int i=0;i<d;i++)put(i,i);
        for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)put(i,j);
        assert(D*r<=160&&r<=6);
        map<array<int,3>,Raw> F;
        auto at=[&](int i,int j,int k)->Raw&{
            array<int,3> t={i,j,k};sort(t.begin(),t.end());return F[t];
        };
        for(int l=0;l<r;l++){
            bool eps=(tag=='G'&&l==0)||(tag=='P'&&l==b);
            for(int h=0;h<D;h++){
                int i=a[h],j=c[h],k=l*D+h;
                if(l<b)at(l,i,j).flip(k);
                if(eps){at(i,i,j).flip(k);at(i,j,j).flip(k);}
            }
            for(int i=0;i<d;i++)J.add((l<b?w(1)<<m[l][i]:0)^(eps?w(1)<<i:0));
        }
        Raw piv[160];
        for(auto& [key,v]:F){
            Raw x=v;
            while(x.any()){
                int i=x._Find_first();
                if(piv[i].none()){piv[i]=x;break;}
                x^=piv[i];
            }
        }
        z free[160]{};
        for(int k=D*r-1;k>=0;k--){
            if(piv[k].none()){assert(n<96);free[k]=z(1)<<n++;}
            else for(int i=piv[k]._Find_next(k);i<r*D;i=piv[k]._Find_next(i))free[k]^=free[i];
            q[k/D][k%D]=free[k];
        }
        for(int l=0;l<r;l++)for(int j=0;j<n;j++){
            w x=0;for(int u0=0;u0<D;u0++)if((q[l][u0]>>j)&1)x^=w(1)<<u0;
            assert(!J.rem(x)); // b2: I(t) <= J
        }
    }
    w multi(u x,u y)const{
        w out=0;
        for(;x;x&=x-1)for(u v=y;v;v&=v-1)out^=w(1)<<m[bit0(x)][bit0(v)];
        return out;
    }
    struct Move{z g,h,weight;};
    vector<Move> moves()const{
        vector<Representative> small;
        if(kind=='G'){
            small=lower(b,1,1);
            for(auto& t:small)t.mat=transpose(t.mat,b);
        }else for(auto& t:glclasses[b])small.push_back({t.mat,t.size});
        z mass=0;vector<Move> out;
        for(auto [h,wt]:small){
            z l=transpose(inv(h,b),b),A=0;
            for(int j=0;j<b;j++)A|=z(col(l,b,j))<<(r*j);
            if(r>b)A|=z(1)<<(r*b+b);
            for(auto [g,v]:lower(d,b,h)){
                z w0=product(wt,v);
                out.push_back({g,A,w0});plusEq(mass,w0);
            }
        }
        z want=product(gl(b),blockOrder(d,b));
        if(kind=='G')want=exact(want,(1u<<b)-1);
        assert(want==mass);return out;
    }
};
struct Quot {
    int D,r,n,k;
    Mat G{};Sub H;
    vector<vector<z>> bad;
    vector<array<z,56>> rows;
    struct Space {Sub A;vector<vector<z>> cond;};
    map<int,Space> spaces;
    map<vector<int>,z> store;
    Quot(const Support& s,const Support::Move& t):D(s.D),r(s.r),n(0),k(s.e-s.r),H(s.J){
        z gt=transpose(t.g,s.d);
        for(int i=0;i<D;i++){
            G[i]=s.multi(col(gt,s.d,s.a[i]),col(gt,s.d,s.c[i]));
            H.add(G[i]^(w(1)<<i));
        }
        Eq eq;
        for(int j=0;j<r;j++){
            z y[56]{};
            for(int i=0;i<D;i++){
                for(w x=G[i];x;x&=x-1)y[bit0(x)]^=s.q[j][i];
                for(int l=0;l<r;l++)if(col(t.h,r,l)>>j&1)y[i]^=s.q[l][i];
            }
            for(int i=0;i<D;i++)eq.add(y[i]);
        }
        n=s.n-eq.rank;if(!n)return;
        rows.resize(1<<r);bad.resize(1<<r);
        for(int j=0;j<r;j++)for(int i=0;i<D;i++)rows[1<<j][i]=eq.rem(s.q[j][i]);
        for(int u0=1;u0<(1<<r);u0++){
            Eq a;
            for(int i=0;i<D;i++){
                z& x=rows[u0][i];
                if(u0&(u0-1))x=rows[u0&(u0-1)][i]^rows[u0&-u0][i];
                if(a.add(x))bad[u0].push_back(x);
            }
            if(!a.rank){n=0;return;}
        }
    }
    // Möbius über alle reduzierten Basen im Kern der Koordinatenabbildung.
    __int128 mob(const Eq& a,int j=0,int next=0,int piv=0)const{
        if(a.rank==n)return 0;
        __int128 v=(__int128(1)<<(n-a.rank))-1;
        for(int i=next;i<r;i++){
            int b=1<<i,mask=(b-1)^piv;
            for(int u0=mask;;u0=(u0-1)&mask){
                Eq e=a;for(z x:bad[b+u0])e.add(x);
                v-=(__int128(1)<<j)*mob(e,j+1,i+1,piv+b);
                if(!u0)break;
            }
        }
        return v;
    }
    Space& space(int id){
        auto [it,neu]=spaces.try_emplace(id);
        auto& a=it->second;if(!neu)return a;
        int p=abs(id)/16,l=abs(id)%16;
        Mat M{};
        for(int i=0;i<D;i++){
            w x=0;
            for(int j=topbit(p);j>=0;j--)
                x=applyCols(G.data(),x)^((p>>j&1)?w(1)<<i:0);
            M[i]=x;
        }
        for(int i=0;i<D;i++){
            w x=id>0?w(1)<<i:H.b[i];
            for(int j=0;j<l&&x;j++)x=applyCols(M.data(),x);
            a.A.add(x);
        }
        return a;
    }
    void conditions(Space& a){
        if(!a.cond.empty())return;
        a.cond.resize(1<<r);
        Mat img{};
        for(int i=0;i<D;i++)img[i]=a.A.rem(w(1)<<i);
        for(int u0=1;u0<(1<<r);u0++){
            z y[56]{};
            for(int i=0;i<D;i++)if(rows[u0][i])
                for(w m=img[i];m;m&=m-1)y[bit0(m)]^=rows[u0][i];
            Eq e;
            for(int i=0;i<D;i++)if(e.add(y[i]))a.cond[u0].push_back(y[i]);
        }
    }
    z count(const vector<int>& ids, const Eq& a,int i){
        if(a.rank==n)return 0;
        if(i==(int)ids.size()){
            __int128 v=mob(a);assert(v>=0);return z(v);
        }
        auto& sp=space(ids[i]);
        if(sp.A.rank==0)return count(ids,a,i+1); // Injektiv, nur u=0
        if(sp.A.rank==D)return product(1u<<r,count(ids,a,i+1));
        conditions(sp);
        z val=0;
        for(int x=0;x<(1<<r);x++){
            Eq p=a;
            for(auto y:sp.cond[x])p.add(y);
            plusEq(val,count(ids,p,i+1));
        }
        return val;
    }
    z moment(vector<int> ids){
        sort(ids.begin(),ids.end());
        auto [it,neu]=store.try_emplace(ids);
        if(neu)it->second=count(ids,{},0);
        return it->second;
    }
    // Y_a annihiliert H und alle Vektoren mit N^a x in I.
    Int hom(int l){
        if(l<0)return 0;
        Int total=0;
        for(const auto& t:typen[l]){
            int b=0,exp=0;
            map<int,int> mult;
            for(int id:t.b){
                exp+=D-space(id).A.rank-r;
                if(id/16==3){b++;mult[id]++;}
            }
            auto scaled=[](Int v,int m)->Int{if(m<0)return divide(v,z(1)<<(-m));return v<<m;};
            Int sum=scaled(moment(t.b),exp+D-H.rank);
            int prev=0;
            for(auto [id,c]:mult){
                auto ids=t.b;
                *find(ids.begin(),ids.end(),id)=-id;
                int delta=space(id).A.rank-space(-id).A.rank;
                sum+=scaled(Int(moment(ids))*((1<<c)-1),exp+prev+delta);
                prev+=c;
            }
            total+=divide(sum,z(1)<<b)*exact(gl(l),t.aut);
        }
        return divide(total,gl(l));
    }
    Int value(){
        if(!n||!moment({}))return 0;
        Int v=hom(k)-hom(k-1);return v;
    }
};
Int run(int d,int e,int step){
    Int total=0;
    for(int r=1;r<=min(e,d+1);r++)for(char tag:{'B','G','P'}){
        if(r>d&&tag!='P')continue;
        Support s(d,e,r,tag);
        auto v=s.moves();Int sum=0;z mass=0;
        for(auto& h:v)plusEq(mass,h.weight);
        double st=omp_get_wtime();
        #pragma omp parallel
        {
            Int part=0;
            #pragma omp for schedule(dynamic,8)
            for(int i=0;i<int(v.size());i+=step){
                Quot q(s,v[i]);part+=q.value()*v[i].weight;
            }
            #pragma omp critical
            sum+=part;
        }
        if(step==1)total+=divide(sum,mass);
        cout<<d<<" "<<e<<" "<<r<<" "<<tag<<" "<<s.n<<" "<<v.size()<<" "<<sum<<" "<<str(mass)<<" "<<omp_get_wtime()-st<<endl;
    }
    return total;
}
int main(int argc,char** argv){
    assert(argc==3);readgl();modules();
    int step=stoi(argv[2]);string sel=argv[1];
    ifstream f("work/eins_plan");assert(f);
    int d,e;string ref;
    while(f>>d>>e>>ref){
        if(sel!=(to_string(d)+","+to_string(e))&&sel!=(ref=="-"?"ziel":"eich"))continue;
        double st=omp_get_wtime();
        Int v=run(d,e,step);
        if(step==1&&ref!="-")assert(ref==v.str());
        cerr<<(step==1?"Summe":"Probe")<<" "<<d<<" "<<e<<" "<<v<<" "<<ref<<" "<<omp_get_wtime()-st<<endl;
    }
}

// Conjugacy classes in the stabilizer of a space of quadratic forms.
// Split off the common radical, then lift pairs of diagonal classes.
#include "common.hpp"
#include "aut_list.hpp"
#include <unordered_set>
#ifdef NDEBUG
#error "Assertions are required"
#endif
using List=vector<int>;
using Class=pair<w,w>; // representative, weight
struct Diagonal { w a,size;vector<w> central; };
vector<Diagonal> linear[6];

void prepare_gl(){
    // For nonidentity B find all units commuting with B by linear elimination.
    ifstream f("work/k3_gl");assert(f);
    int l;w weight;z mass[6]{};
    while(f>>l>>weight){
        w a=0;
        for(int i=0;i<l;i++){w x;f>>x;assert(f&&x<(1u<<l));a|=x<<(i*l);}
        if(l<1||l>5)continue;
        assert(inv(a,l));vector<w> central;
        if(a==eye(l)){
            for(int i=0;i<l;i++)for(int j=0;j<l;j++)if(i!=j)
                central.push_back(a^(w(1)<<(l*i+j)));
            assert(weight==1);
        }else{
            Gauss<w,32> eq;
            for(int j=0;j<l;j++)for(int i=0;i<l;i++){
                w row=0;
                for(int k=0;k<l;k++){
                    if((col(a,l,j)>>k)&1)row^=w(1)<<(l*k+i);
                    if((col(a,l,k)>>i)&1)row^=w(1)<<(l*j+k);
                }
                eq.add(row);
            }
            auto basis=eq.kernel(l*l);assert(basis.size()<=17);
            w x=0;
            for(u i=1;i<(1u<<basis.size());i++){
                x^=basis[bit0(i)];
                if(inv(x,l)){
                    assert(times(a,x,l)==times(x,a,l));
                    central.push_back(x);
                }
            }
            assert(product(central.size(),weight)==gl(l));
        }
        linear[l].push_back({a,weight,move(central)});plusEq(mass[l],weight);
    }
    assert(f.eof());
    for(l=1;l<=5;l++)assert(mass[l]==gl(l));
}

// X is the lower left block. Translation by a shear adds Y A + B Y.
// The product of the two diagonal centralizers acts on the cokernel.
void lift(int b,int l,const Diagonal& A,const Diagonal& B,vector<Class>& out){
    Gauss<u,16> images;
    for(int i=0;i<b;i++)for(int j=0;j<l;j++){
        u x=col(B.a,l,j)<<(l*i);
        for(int k=0;k<b;k++)if(col(A.a,b,k)>>i&1)x^=1u<<(k*l+j);
        images.add(x);
    }
    u free=0;
    for(int i=0;i<b*l;i++)if(!images.b[i])free|=1u<<i;
    vector<bool> seen(1u<<(l*b));
    int d=b+l;w base=0;z mass=0;
    for(int j=0;j<b;j++)base|=w(col(A.a,b,j))<<(d*j);
    for(int j=0;j<l;j++)base|=w(col(B.a,l,j))<<(d*(j+b)+b);
    for(u x=free;;x=(x-1)&free){
        if(!seen[x]){
            vector<u> orbit{x};seen[x]=true;
            auto add=[&](u y){
                y=images.rem(y);assert(!(y&~free));
                if(!seen[y]){seen[y]=true;orbit.push_back(y);}
            };
            for(u i=0;i<orbit.size()&&orbit[i];i++){
                u v=orbit[i];
                for(w m:A.central){
                    u y=0;
                    for(int j=0;j<b;j++)for(u k=col(m,b,j);k;k&=k-1)y^=col(v,l,bit0(k))<<(j*l);
                    add(y);
                }
                for(w m:B.central){
                    u y=0;
                    for(int j=0;j<b;j++)y|=act(m,l,col(v,l,j))<<(j*l);
                    add(y);
                }
            }
            w g=base;
            for(int i=0;i<b;i++)g|=w(col(x,l,i))<<(d*i+b);
            z mult=product(orbit.size(),1u<<images.rank);plusEq(mass,mult);
            z wt=product(mult,product(A.size,B.size));assert(wt<=gl(d));
            out.emplace_back(g,w(wt));
        }
        if(!x)break;
    }
    assert(mass==(1u<<(b*l)));
}

w max_active=0;
vector<Class> classes(int d,const List& q,w order){
    // W = common radical, including the condition q(w)=0.
    int n=1<<d;
    int val[128]{},mon[7][7]{},D=d;
    for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)mon[i][j]=D++;
    for(int x=1;x<n;x++){
        u v=x;
        for(int i=0;i<d;i++)if((x>>i)&1)for(int j=i+1;j<d;j++)if((x>>j)&1)v|=1u<<mon[i][j];
        for(u k=0;k<q.size();k++)val[x]|=__builtin_parity(v&q[k])<<k;
    }
    Gauss<u,8> space;List rad,active;
    for(int x=1;x<n;x++)if(!val[x]){
        int i=0;
        while(i<d && val[x^(1<<i)]==val[1<<i])i++;
        if(i==d&&space.add(x))rad.push_back(x);
    }
    for(int i=0;i<d;i++)if(space.add(1<<i))active.push_back(1<<i);
    int b=active.size(),l=rad.size();assert(b>=2&&b+l==d&&l<=5);
    w basis=0;
    for(int j=0;j<d;j++)basis|=w(j<b?active[j]:rad[j-b])<<(d*j);
    w back=inv(basis,d);assert(back);
    List forms(q.size());
    auto put=[&](int bit,int x){for(u i=0;i<q.size();i++)forms[i]|=((x>>i)&1)<<bit;};
    for(int j=0;j<b;j++)put(j,val[active[j]]);
    int k=b;
    for(int i=0;i<b;i++)for(int j=i+1;j<b;j++)
        put(k++,val[active[i]^active[j]]^val[active[i]]^val[active[j]]);
    w small=exact(order,product(gl(l),1u<<(b*l)));
    assert(small==aut_order(b,forms));
    if(!l&&b<=5&&small==gl(b)){vector<Class> result; z mass=0; for(auto& a:linear[b]){result.emplace_back(a.a,a.size);plusEq(mass,a.size);}assert(mass==order);return result;}
    if(small>max_active){max_active=small;cerr<<"active "<<b<<" "<<small<<endl;} assert(small<=10000000);
    // Enumerate the active group by a generating subset of a transversal.
    unordered_set<w> H;H.reserve(small);vector<w> elements{eye(b)},gens;
    H.insert(eye(b));
    for(auto& mat:aut_matrices(b,forms,true)){
        w m=0;for(int i=0;i<b;i++)m|=w(mat[i])<<(b*i);
        if(H.count(m))continue;
        gens.push_back(m);
        for(u j=0;j<elements.size();j++)for(w a:gens){
            w y=times(a,elements[j],b);
            if(H.insert(y).second)elements.push_back(y);
        }
        if(elements.size()==small)break;
    }
    assert(elements.size()==small);
    vector<w> inverse;
    for(w g:gens)inverse.push_back(inv(g,b));
    vector<Class> out;
    for(w a:elements)if(H.erase(a)){
        vector<w> orbit{a};
        for(u i=0;i<orbit.size();i++)for(u j=0;j<gens.size();j++){
            w y=times(times(gens[j],orbit[i],b),inverse[j],b);
            if(H.erase(y))orbit.push_back(y);
        }
        if(!l)out.emplace_back(a,orbit.size());
        else{
            Diagonal A{a,orbit.size(),{}};
            if(a==eye(b))A.central=gens;
            else{
                for(w m:elements)if(times(m,a,b)==times(a,m,b))A.central.push_back(m);
                assert(product(A.size,A.central.size())==small);
            }
            for(auto& B:linear[l])lift(b,l,A,B,out);
        }
    }
    assert(H.empty());
    z total=0;int id=0;
    for(auto& [g,size]:out){
        g=times(times(basis,g,d),back,d);
        assert(inv(g,d)&&size&&order%size==0);
        if(g==eye(d)){id++;assert(size==1);}
        plusEq(total,size);
    }
    assert(id==1&&total==order);
    return out;
}

int main(int argc,char** argv){
    assert(argc==2);
    prepare_gl();
    int e=atoi(argv[1]),d,t,id,count=0;
    w order,maxactive=0;
    while(cin>>id>>d>>t>>order){
        assert(2<=d&&d<=7&&2<=e&&e<=6&&d+e<=10);
        List q(e);for(int& x:q)cin>>x;
        assert(cin&&order&&gl(d)%order==0&&t>0);
        if(order<=192)continue;
        auto rows=classes(d,q,order);
        cout<<d+e<<" "<<id<<" "<<d<<" "<<order<<" "<<rows.size()<<"\n";
        for(auto [g,size]:rows){
            cout<<size;
            for(int i=0;i<d;i++)cout<<" "<<col(g,d,i);
            cout<<"\n";
        }
        count++;
    }
    cout.flush();assert(cin.eof()&&cout);
    cerr<<"large "<<count<<" max active "<<max_active<<"\n";
}

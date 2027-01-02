#include "ganz.hpp"
// Eigene breite PC-Rechnung für zweite Dimension zwei. Wortverfahren nach vier/zentral.hpp.
struct Pc{
    int d,b,t,D=0;
    w q[2];u sy[3]{};
    int a[45]{},c[45]{},m[9][9]{};
    struct Elem{u word=0,tag=0;};
    Elem rel[11][11]{};
    vector<z> stabs;
    void read(istream& f){
        f>>b>>q[0]>>q[1]>>t;
        assert(2<=d&&d<=9&&b<=d&&t<=3);
        for(int i=0;i<t;i++)f>>sy[i];
        u count;f>>count;
        for(u i=0;i<count;i++){w g;f>>g;assert(f&&inv(g,b));stabs.push_back(g);}
        auto put=[&](int i,int j){
            a[D]=i;c[D]=j;m[i][j]=m[j][i]=D;
            for(int l=0;l<2;l++)if(q[l]>>D&1)rel[j][i].word|=1u<<(d+l);
            D++;
        };
        for(int i=0;i<d;i++)put(i,i);
        for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)put(i,j);
        for(int i=0;i<=d;i++)for(int j=0;j<2;j++)for(int l=0;l<t;l++)
            if(sy[l]>>(2*i+j)&1)rel[d+j][i==d?d+j:i].tag^=1u<<l;
    }
    void append(Elem& x,int i)const{
        u tail=x.word&(~0u<<i);
        if(!tail){x.word|=1u<<i;return;}
        int j=topbit(tail);x.word^=1u<<j;
        if(i!=j){append(x,i);append(x,j);}
        add(x,rel[j][i]);
    }
    void add(Elem& x,Elem y)const{
        for(u k=y.word;k;k&=k-1)append(x,bit0(k));
        x.tag^=y.tag;
    }
    w multi(u x,u y)const{
        w out=0;
        for(;x;x&=x-1)for(u v=y;v;v&=v-1)out^=w(1)<<m[bit0(x)][bit0(v)];
        return out;
    }
    z count(z g,int h)const{
        z gt=transpose(g,d);
        w G[45]{};
        for(int i=0;i<D;i++)G[i]=multi(col(gt,d,a[i]),col(gt,d,c[i]));
        u H[2]{};
        for(int i=0;i<2;i++){
            w x=applyCols(G,q[i]);int j=1;
            while(j<4&&applyCols(q,j)!=x)j++;
            assert(j<4);
            for(int l=0;l<2;l++)if(j>>l&1)H[l]|=1u<<i;
        }
        assert(H[0]&&H[1]&&H[0]!=H[1]);
        u T[3]{};
        for(int l=0;l<t;l++){
            u row=0;
            for(int i=0;i<=d;i++)for(int j=0;j<2;j++){
                u x=i==d?(1u<<d):col(g,d,i),v=0;
                for(;x;x&=x-1)v^=sy[l]>>(2*bit0(x));
                if(parity(v&H[j]))row|=1u<<(2*i+j);
            }
            u r=1;while(r<(1u<<t)&&applyCols(sy,r)!=row)r++;
            assert(r<(1u<<t));T[l]=r;
        }
        w C[3]{};
        for(int j=0;j<D;j++){
            int i=a[j],l=c[j];Elem x{col(g,d,l)},y{};
            add(x,{col(g,d,i)});
            if(i!=l){y.word=col(g,d,i);add(y,{col(g,d,l)});}
            for(u v=rel[l][i].word>>d;v;v&=v-1)add(y,{H[bit0(v)]<<d});
            assert(x.word==y.word);
            for(u v=x.tag^y.tag;v;v&=v-1)C[bit0(v)]|=w(1)<<j;
        }
        assert(h*D<128);z sum=0;int stable=0;
        rref<u>(t,h,[&](const u* R){
            z A[3]{},off=0;
            u B[3]{};
            for(int i=0;i<h;i++){
                u x=applyCols(T,R[i]);
                for(int j=0;j<h;j++)if(x>>bit0(R[j])&1){x^=R[j];A[j]|=z(1)<<(D*i);}
                if(x)return;
                off|=z(applyCols(C,R[i]))<<(D*i);
                B[i]=applyCols(sy,R[i]);
            }
            stable++; Gauss<z,128> e;
            for(int i=0;i<h;i++){
                for(w x:q)e.add(z(x)<<(D*i));
                for(int j=0;j<D;j++)e.add((z(G[j])<<(D*i))^(A[i]<<j));
            }
            for(int j=0;j<2;j++)for(int l=0;l<d;l++){
                z x=0;
                for(int i=0;i<h;i++){
                    w y=(B[i]>>(2*d+j)&1)?w(1)<<l:0;
                    for(int s=0;s<d;s++)if((B[i]>>(2*s+j))&1)y^=w(1)<<m[l][s];
                    x|=z(y)<<(D*i);
                }
                e.add(x);
            }
            if(!e.add(off))plusEq(sum,z(1)<<(h*D-e.rank));
        });
        if(g==eye(d))assert(z(stable)==gr(t,h));
        return sum;
    }
    #include "tafel2.hpp"
    Int solve(int h,int step){
        Int total=0;z mass=0;
        for(z a0:stabs){
            auto v=lower(d,b,a0);
            for(auto& x:v)plusEq(mass,x.weight);
            #pragma omp parallel
            {
                Int part=0;
                #pragma omp for schedule(dynamic,32)
                for(int i=0;i<int(v.size());i+=step){z x=count(v[i].mat,h);assert(x==tafel(v[i].mat,h));part+=Int(x)*v[i].weight;}
                #pragma omp critical
                total+=part;
            }
        }
        assert(mass==product(stabs.size(),blockOrder(d,b)));
        return step==1?divide(total,mass):0;
    }
};
int main(int argc,char** argv){
    assert(argc>=3);readgl();
    int step=stoi(argv[1]);
    for(int i=2;i<argc;i++){
        int id=stoi(argv[i]),d=id/10,h=id%10;assert(h==2||h==3);
        double st=omp_get_wtime();
        ifstream f("work/zwei"+to_string(d));assert(f);
        Int tot=0;int n=0;
        for(;;){
            Pc p{};if(!(f>>p.d))break;
            assert(p.d==d);p.read(f);
            if(p.t<h)continue;
            Int x=p.solve(h,step);tot+=x;
            cout<<d<<" "<<h<<" "<<p.b<<" "<<p.q[0]<<" "<<p.q[1]<<" "<<x<<endl;n++;
        }
        assert(n&&f.eof());
        cerr<<(step==1?"Summe":"Probe")<<" "<<d<<" "<<h<<" "<<tot<<" "<<n<<" "<<omp_get_wtime()-st<<endl;
    }
}

// At fixed polar parts, projecting the cubic equations onto square-free
// monomials eliminates the same columns for every choice of square terms.
// The residual columns have only d^2 possible entries X_i^2 X_j, and
// depend affinely on the section. Tabulate the two halves separately.
struct RankTest {
    using Block=array<u64,25>;
    int split,mask,k=0;
    vector<Block> low,high;
    RankTest(const Rows& a,const Rows& l,const Split& L){
        int n=L.m*a.size();
        split=n/2;mask=(1<<split)-1;
        U squareFree=0;
        for(int i=0;i<d;i++)for(int j=i+1;j<d;j++)for(int h=j+1;h<d;h++)
            squareFree|=U(1)<<var[i][j][h];
        U pivot[128]{};
        int bits[128]{},num=0;
        Block base{},step[21]{};
        Rows q=l;for(int f:a)q.push_back(f<<d);
        for(int f:q)for(int j=0;j<=d;j++){
            U v=0;
            for(int x=f;x;x&=x-1)v^=cube[j][bit(x)];
            int used=1<<num++;
            while(v&squareFree){
                U x=v&squareFree;
                int i=u64(x)?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);
                if(!pivot[i]){pivot[i]=v;bits[i]=used;break;}
                v^=pivot[i];used^=bits[i];
            }
            if(v&squareFree)continue;
            assert(k<int(base.size()));
            for(int x=0;x<d;x++)for(int y=0;y<d;y++)if((v>>var[x][x][y])&1)base[k]|=1ULL<<(x*d+y);
            for(int t=used;t;t&=t-1){
                int f0=bit(t)/(d+1)-L.r,y=bit(t)%(d+1);
                if(f0<0||y==d)continue;
                for(int b=0;b<L.m;b++)step[f0*L.m+b][k]^=1ULL<<(bit(L.lift[b])*d+y);
            }
            k++;
        }
        low.resize(1<<split);high.resize(1<<(n-split));low[0]=base;
        for(int i=1;i<=mask;i++)for(int j=0;j<k;j++)
            low[i][j]=low[i&(i-1)][j]^step[bit(i)][j];
        for(int i=1;i<int(high.size());i++)for(int j=0;j<k;j++)
            high[i][j]=high[i&(i-1)][j]^step[split+bit(i)][j];
    }
    int nullity(int x)const{
        auto& a=low[x&mask];auto& b=high[x>>split];
        u64 pivot[49]={};int t=k;
        for(int i=0;i<k;i++){
            u64 v=a[i]^b[i];
            while(v){
                int j=__builtin_ctzll(v);
                if(!pivot[j]){pivot[j]=v;t--;break;}
                v^=pivot[j];
            }
        }
        return t;
    }
};

#ifndef GRUPPEN2048_AUT_HPP
#define GRUPPEN2048_AUT_HPP
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <vector>

// The quadratic map Q: V -> W is stored by its independent coordinate
// polynomials. An invertible g on V fixes their span precisely when
// Q(gx)=h Q(x) for one invertible h on W. This routine counts g only.
// It uses the orbit-stabilizer theorem on an ordered basis of V.
namespace gruppen2048_aut {
class Solver {
    using byte=std::uint8_t;
    using word=std::uint64_t;
    int d,n,e,m;
    byte qval[128], freq[64]={}, lin[128]={};
    word color[128]={};
    int src[7], dest[7], candidates[7][128], count[7]={};
    // Each input vector from W is either independent (code 64 + bit)
    // or a combination of the preceding independent inputs (code <64).
    int code[7][8], initial[7], num_free;
    byte image[64]={};
    byte span[128]={};
    bool used[128]={};
    static word mix(word x) {
        x = (x^(x>>30))*UINT64_C(0xbf58476d1ce4e5b9);
        x = (x^(x>>27))*UINT64_C(0x94d049bb133111eb);
        return x^(x>>31);
    }
    void prepare_values(const std::vector<int>& q) {
        int b[7][7]={}, a[7]={};
        for(int h=0;h<e;++h) {
            for(int i=0;i<d;++i) a[i]|=((q[h]>>i)&1)<<h;
            int k=d;
            for(int i=0;i<d;++i) for(int j=i+1;j<d;++j)
                b[i][j]|=((q[h]>>k++)&1)<<h;
        }
        qval[0]=0;
        for(int x=1;x<n;++x) {
            int i=__builtin_ctz(x), y=x&(x-1), f=a[i]^qval[y];
            for(int z=y;z;z&=z-1) f^=b[i][__builtin_ctz(z)];
            qval[x]=f;
        }
        for(int x=0;x<n;++x) ++freq[qval[x]];
        // Colors are only necessary conditions. Hash collisions may
        // increase work but can never alter an answer.
        for(int x=0;x<n;++x)
            lin[x]=(qval[x]==0?128:0) | (freq[qval[x]]&127);
        if((d==5&&e==5)||(d==6&&e==4)){
            // Unordered pairs {y,y+x} give invariant colors. Only the
            // subsequent basis search can identify two quadratic maps.
            word w[64],polar[32];
            for(int y=0;y<n;y++)w[y]=mix(lin[y]+1);
            for(int j=0;j<(1<<e);j++)polar[j]=mix(freq[j]+1+(j==0?256:0));
            for(int x=1;x<n;x++){
                word h=w[x];
                int bit=x&-x;
                for(int i=0;i<n/2;i++){
                    int y=i+(i&-bit);
                    int z=y^x;
                    int p=qval[x]^qval[y]^qval[z];
                    h+=w[y]*w[z]*(polar[p]+(p==qval[x]));
                }
                color[x]=h;
            }
            return;
        }
        for(int x=1;x<n;++x) {
            word h=mix(lin[x]+1);
            for(int y=0;y<n;++y) {
                int p=qval[x]^qval[y]^qval[x^y];
                word token=lin[y] + (word(lin[x^y])<<8) + (word(freq[p])<<16)
                           + (word(p==0)<<24) + (word(p==qval[x])<<25);
                h+=mix(token);
            }
            color[x]=h;
        }
    }
    void prepare_basis() {
        int size[128]={}, index[64], pre[64]={};
        std::fill(index,index+64,-1);
        index[0]=0;
        num_free=0;
        for(int x=1;x<n;++x) for(int y=1;y<n;++y) size[x]+=color[x]==color[y];
        int len=1;
        auto encode=[&](int w) {
            if(index[w]>=0) return index[w];
            int b=1<<num_free++;
            for(int i=0;i<b;++i) {pre[i+b]=pre[i]^w;index[pre[i+b]]=i+b;}
            return 64+b;
        };
        used[0]=true;
        for(int i=0;i<d;++i) {
            int x=0;
            for(int y=1;y<n;++y) if(!used[y] && (!x || size[y]<size[x])) x=y;
            assert(x!=0);
            src[i]=x;
            for(int y=1;y<n;++y) if(color[x]==color[y])
                candidates[i][count[i]++]=y;
            initial[i]=1<<num_free;
            code[i][0]=encode(qval[x]);
            for(int j=0;j<i;++j)
                code[i][j+1]=encode(qval[x]^qval[src[j]]^qval[x^src[j]]);
            for(int j=0;j<len;++j) {span[j+len]=span[j]^x;used[span[j+len]]=true;}
            len*=2;
        }
        assert(num_free==e);
        std::fill(used+1,used+n,false);
    }
    bool check(int c, int v) {
        if(c<64) return image[c]==v;
        int b=c-64;
        for(int k=0;k<b;++k) if(image[k]==v) return false;
        for(int k=0;k<b;++k) image[b+k]=image[k]^v;
        return true;
    }
    bool assign(int i,int y) {
        int f=qval[y];
        if(!check(code[i][0],f)) return false;
        for(int j=0;j<i;++j) {
            int z=y^dest[j];
            if(color[src[i]^src[j]]!=color[z]) return false;
            if(!check(code[i][j+1],f^qval[dest[j]]^qval[z])) return false;
        }
        dest[i]=y;
        return true;
    }
    void extend(int i,int y) {
        for(int j=0;j<(1<<i);++j) {
            int z=span[j]^y;
            span[j+(1<<i)]=z;
            used[z]=true;
        }
    }
    void remove(int i) {
        for(int j=(1<<i);j<(2<<i);++j) used[span[j]]=false;
    }
    bool possible(int i) {
        if(i==d) return true;
        for(int j=0;j<count[i];++j) {
            int y=candidates[i][j];
            if(used[y] || !assign(i,y)) continue;
            extend(i,y);
            bool ok=possible(i+1);
            remove(i);
            if(ok) return true;
        }
        return false;
    }
public:
    explicit Solver(int dim, const std::vector<int>& q)
        : d(dim), n(1<<d), e(int(q.size())), m(1<<e) {
        assert(d>=0 && d<=7 && e<=6);
        prepare_values(q);
        prepare_basis();
    }
    word order() {
        word answer=1;
        for(int i=0;i<d;++i) {
            int orbit=1; // identity always works
            for(int j=0;j<count[i];++j) {
                int y=candidates[i][j];
                if(y==src[i] || used[y] || !assign(i,y)) continue;
                extend(i,y);
                orbit+=possible(i+1);
                remove(i);
            }
            answer*=orbit;
            bool ok=assign(i,src[i]);
            assert(ok); (void)ok;
            extend(i,src[i]);
        }
        return answer;
    }
};
}
inline std::uint64_t aut_order(int d, const std::vector<int>& q) {
    return gruppen2048_aut::Solver(d,q).order();
}
#endif

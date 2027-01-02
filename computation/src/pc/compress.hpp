#pragma once
#include <unordered_map>
// In a complete frame stabilizer the first block determines all upper
// blocks. Conjugate there, merging only elements in this same stabilizer.
// Generators of the same cyclic subgroup also have identical fixed sets.
template<class Read,class Visit>
void byClass(int n,int d,Read read,Visit consume){
    if(n<6){for(int i=0;i<n;i++)consume(i,1);return;}
    auto pack=[&](const Matrix& m){
        u64 z=0;for(int i=0;i<d;i++)z|=u64(m.col[i])<<(7*i);
        return z;
    };
    unordered_map<u64,int> index;index.reserve(n);
    vector<Matrix> group(n),inv(n);
    for(int i=0;i<n;i++){
        group[i]=read(i);inv[i]=group[i].inverse(d);
        assert(index.emplace(pack(group[i]),i).second);
    }
    vector<char> seen(n);
    int total=0;
    for(int i=0;i<n;i++)if(!seen[i]){
        auto& m=group[i];int weight=0;
        for(int j=0;j<n;j++){
            Matrix z;
            for(int k=0;k<d;k++)z.col[k]=group[j](m(inv[j].col[k]));
            int k=index.at(pack(z));
            if(seen[k])continue;
            Matrix y=z;int order=1;
            for(;;){
                int h=0;
                while(h<d&&y.col[h]==unit(h))h++;
                if(h==d)break;
                for(int l=0;l<d;l++)y.col[l]=z(y.col[l]);
                assert(++order<=n);
            }
            assert(n%order==0);
            for(int r=1;r<=order;r++){
                for(int l=0;l<d;l++)y.col[l]=z(y.col[l]);
                if(gcd(r,order)!=1)continue;
                int a=index.at(pack(y));assert(!seen[a]);
                seen[a]=true;weight++;
            }
        }
        assert(weight);total+=weight;consume(i,weight);
    }
    assert(total==n);
}

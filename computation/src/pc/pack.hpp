#pragma once
#include <immintrin.h>
// Rangnummer nach Pivotmenge, danach RREF-Zeilen von niedrigem Pivot an.
struct Pack{
    using W=uint64_t;
    struct Part{W base;unsigned p,mask[5];int len[5];};
    vector<Part> parts;int pos[32768]{};W limit=0;
    Pack(){
        for(unsigned p=1;p<32768;p++)if(__builtin_popcount(p)==5){
            Part v{limit,p,{},{}};int r=0,k=0;
            for(unsigned a=p;a;a&=a-1){
                v.mask[r]=32767u&~p&~((a&-a)-1);
                k+=v.len[r]=__builtin_popcount(v.mask[r]);r++;
            }
            pos[p]=parts.size();parts.push_back(v);
            assert(k<=50);limit+=W(1)<<k;
        }
        assert(limit<(W(1)<<52));
    }
    W encode(const vector<int>& q,int t,W ord)const{
        unsigned b[15]{},p=0;
        for(unsigned v:q){
            for(;v;){
                int j=__builtin_ctz(v);
                if(!b[j]){b[j]=v;p|=1u<<j;break;}
                v^=b[j];
            }
        }
        assert(__builtin_popcount(p)==5);
        auto& m=parts[pos[p]];W val=0;int k=5;
        for(int i=14;i>=0;i--)if(b[i]){
            unsigned x=b[i]&p&~(1u<<i);
            for(;x;x&=x-1)b[i]^=b[__builtin_ctz(x)];
            --k;val=(val<<m.len[k])|_pext_u32(b[i],m.mask[k]);
        }
        assert(val+m.base<limit&&t>=2&&t<=15&&ord);
        return (val+m.base)|(W(t)<<52)|((ord>192?255:ord)<<56);
    }
    void decode(W code,vector<int>& q)const{
        W u=code&((W(1)<<52)-1);assert(u<limit);
        auto it=upper_bound(parts.begin(),parts.end(),u,[](W x,const Part& m){return x<m.base;});
        --it;u-=it->base;int k=0;q.resize(5);
        for(unsigned x=it->p;x;x&=x-1){
            q[k]=(x&-x)|_pdep_u32(unsigned(u),it->mask[k]);
            u>>=it->len[k++];
        }
        assert(!u&&k==5);
    }
};

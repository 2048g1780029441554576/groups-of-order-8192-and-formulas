#pragma once
#include <memory>
#include <span>
// All Boolean polynomials for one diagonal action have the same lifetime.
// Share immutable arrays instead of copying words and allocating each sum.
struct Pool {
    vector<unique_ptr<u64[]>> blocks;
    size_t index=0,free=0;
    u64* next=nullptr;
    void reset(){index=free=0;}
    u64* allocate(size_t n){
        if(free<n){
            constexpr size_t block=16384;
            assert(n<=SIZE_MAX/sizeof(u64));
            if(index==blocks.size())blocks.emplace_back(new u64[max(n,block)]);
            else if(n>block)blocks[index].reset(new u64[n]);
            next=blocks[index++].get();
            free=max(n,block);
        }
        auto p=next;next+=n;free-=n;return p;
    }
};
inline thread_local Pool pool;
// Reclaim all temporary polynomials on return from a recursive branch.
struct Region {
    size_t index=pool.index,free=pool.free;
    u64* next=pool.next;
    ~Region(){pool.index=index;pool.free=free;pool.next=next;}
};
struct BP {
    span<const u64> m;
    BP()=default;
    explicit BP(u64 x){
        static const u64 unit=0;
        if(!x)m={&unit,1};
        else{auto p=pool.allocate(1);*p=x;m={p,1};}
    }
    explicit operator bool()const{return !m.empty();}
    BP& operator^=(const BP& b){
        if(!b)return *this;
        if(!*this){m=b.m;return *this;}
        if(m.data()==b.m.data()&&m.size()==b.m.size()){m={};return *this;}
        auto p=pool.allocate(m.size()+b.m.size());
        auto q=set_symmetric_difference(m.begin(),m.end(),b.m.begin(),b.m.end(),p);
        m={p,q};return *this;
    }
    friend BP operator^(BP a,BP b){return a^=b;}
    friend BP operator&(BP a,BP b){
        if(!a||!b)return {};
        if(a.m.size()==1&&!a.m[0])return b;
        if(b.m.size()==1&&!b.m[0])return a;
        if(a.m.size()==b.m.size()&&equal(a.m.begin(),a.m.end(),b.m.begin()))return a;
        assert(a.m.size()<=SIZE_MAX/b.m.size());
        if(a.m.size()*b.m.size()>=256){
            vector<u64> temp;
            if(!parityProduct(a.m,b.m,temp)){
                temp.reserve(a.m.size()*b.m.size());
                for(u64 x:a.m)for(u64 y:b.m)temp.push_back(x|y);
                sort(temp.begin(),temp.end());
                size_t k=0;
                for(auto x:temp){
                    if(k&&temp[k-1]==x)--k;
                    else temp[k++]=x;
                }
                temp.resize(k);
            }
            if(temp.empty())return {};
            BP out;auto p=pool.allocate(temp.size());
            copy(temp.begin(),temp.end(),p);out.m={p,temp.size()};return out;
        }
        u64* p=pool.allocate(a.m.size()*b.m.size()),*q=p;
        for(u64 x:a.m)for(u64 y:b.m)*q++=x|y;
        sort(p,q);
        u64* end=p;
        for(auto i=p;i!=q;i++){
            if(end>p&&end[-1]==*i)--end;
            else *end++=*i;
        }
        BP out;out.m={p,end};return out;
    }
    int degree()const{
        int d=0;for(auto x:m)d=max(d,__builtin_popcountll(x));return d;
    }
    void sub(u64 bit,BP rhs){
        if(none_of(m.begin(),m.end(),[&](u64 x){return x&bit;}))return;
        if(m.size()==1&&m[0]==bit){m=rhs.m;return;}
        BP a,b;
        assert(m.size()<=SIZE_MAX/2);
        auto p=pool.allocate(2*m.size()),q=p+m.size(),x=p,y=q;
        for(auto v:m)if(v&bit)*x++=v^bit;else *y++=v;
        a.m={p,x};b.m={q,y};*this=b^(a&rhs);
    }
};

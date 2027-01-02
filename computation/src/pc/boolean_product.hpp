#pragma once
// In the Boolean quotient X^a X^b = X^(a OR b). Work only on bits
// in the union of the supports. Each occurrence toggles its coefficient.
// Compression preserves numerical order on subsets of a fixed mask.
template<class Terms> bool parityProduct(const Terms& a,const Terms& b,vector<u64>& out){
    u64 mask=0;
    for(u64 x:a)mask|=x;
    for(u64 y:b)mask|=y;
    int n=__builtin_popcountll(mask);
    if(n>26)return false;
    size_t words=size_t(1)<<max(n-6,0);
    if(words>2*a.size()*b.size())return false;
    vector<u64> bits(words);
    vector<unsigned> rhs;rhs.reserve(b.size());
    for(u64 y:b)rhs.push_back(_pext_u64(y,mask));
    for(u64 x:a){
        unsigned u=_pext_u64(x,mask);
        for(unsigned v:rhs){
            unsigned z=u|v;
            bits[z>>6]^=u64(1)<<(z&63);
        }
    }
    for(size_t i=0;i<words;i++)
        for(u64 x=bits[i];x;x&=x-1)
            out.push_back(_pdep_u64((i<<6)+__builtin_ctzll(x),mask));
#ifdef CHECK_PRODUCT
    vector<u64> ref;
    for(u64 x:a)for(u64 y:b)ref.push_back(x|y);
    sort(ref.begin(),ref.end());size_t k=0;
    for(u64 x:ref){
        if(k&&ref[k-1]==x)--k;
        else ref[k++]=x;
    }
    ref.resize(k);assert(out==ref);
#endif
    return true;
}

#pragma once
struct wide{
    using T=__uint128_t;
    T a,b;
    wide(T x=0,T y=0):a(x),b(y){}
    explicit operator bool()const{return a||b;}
    wide operator<<(int n)const{if(n<0||n>=256)__builtin_trap();return n>=128?wide(0,a<<(n-128)):n?wide(a<<n,(b<<n)|(a>>(128-n))):*this;}
    wide& operator^=(const wide& x){a^=x.a;b^=x.b;return *this;}
    wide operator^(const wide& x)const{return wide(a^x.a,b^x.b);}
    wide operator&(const wide& x)const{return wide(a&x.a,b&x.b);}
    wide operator&=(const wide& x){a&=x.a;b&=x.b;return *this;}
    wide operator-(int x)const{return {a-x,b-(a<T(x))};}
};
inline int bit0(const wide& x){
    auto f=[](wide::T a){return (unsigned long long)a?__builtin_ctzll(a):64+__builtin_ctzll(a>>64);};
    return x.a?f(x.a):128+f(x.b);
}

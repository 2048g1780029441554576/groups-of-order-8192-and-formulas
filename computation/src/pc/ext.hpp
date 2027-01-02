#pragma once
#include "../core/e_base.hpp"
// Nur nichtnegative ganze Zahlen und exakte Division durch einen <2^127 Nenner.
struct Int{
    z a=0,b=0;
    Int(z x=0):a(x){}
    Int(z x,z y):a(x),b(y){}
    Int& operator+=(Int x){
        bool carry=__builtin_add_overflow(a,x.a,&a);
        plusEq(b,x.b);plusEq(b,carry);return *this;
    }
    Int operator-(Int x)const{
        assert(b>x.b||(b==x.b&&a>=x.a));return {a-x.a,b-x.b-(a<x.a)};
    }
    Int operator*(z x)const{
        z y;
        if(!b&&!__builtin_mul_overflow(x,a,&y))return Int(y);
        z lo=z(w(a))*w(x),h=product(b,x);
        plusEq(h,(a>>64)*(x>>64));
        Int v(lo,h);
        for(z t:{z(w(a))*(x>>64),z(w(x))*(a>>64)})v+=Int(t<<64,t>>64);
        return v;
    }
    Int operator<<(int s)const{
        assert(0<=s&&s<256);if(!s)return *this;
        if(s>=128){assert(!b);return Int(0,a)<<(s-128);}
        assert(!(b>>(128-s)));return {a<<s,(b<<s)|(a>>(128-s))};
    }
    string str()const{
        if(!b)return ext::str(a);
        string s;w t[]={w(a),w(a>>64),w(b),w(b>>64)};
        do{
            z u=0;
            for(int i=3;i>=0;i--){u=(u<<64)|t[i];t[i]=w(u/10);u%=10;}
            s+=char('0'+u);
        }while(t[0]||t[1]||t[2]||t[3]);
        reverse(s.begin(),s.end());return s;
    }
};
inline ostream& operator<<(ostream& o,Int x){return o<<x.str();}
inline Int divide(Int x,z d){
    if(!x.b)return exact(x.a,d);
    assert(d&&!(d>>127));
    Int v(0,x.b/d);z r=x.b%d;
    for(int i=127;i>=0;i--){
        r=(r<<1)|((x.a>>i)&1);
        if(r>=d){r-=d;v.a|=z(1)<<i;}
    }
    assert(!r);return v;
}

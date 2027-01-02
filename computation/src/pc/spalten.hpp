#pragma once
#include "common.hpp"
namespace Alt {
// Columns B(-,w) in V* x V*, together with one S-value in Z per column.
struct Map{w P,A;u R;}; // P=g^(-t)
struct Plane{
    int b=0,r=0;
    u x[6]={},y[6]={},s[6]={};
    u at(int i)const{return x[i]|(y[i]<<8)|(s[i]<<16);}
    u eval(u w0)const{
        u z0=0;
        for(;w0;w0&=w0-1)z0^=at(bit0(w0));
        return z0;
    }
    bool full()const{
        int sz=1;
        u vec[2]={};
        auto add=[&](u a){if(!a||sz>2)return;if(sz==1){vec[1]=a;sz++;}else if(a!=vec[1])sz++;};
        for(int i=0;i<r;i++){
            add(s[i]);
            for(int j=0;j<b;j++)add(((x[i]>>j)&1)+2*((y[i]>>j)&1));
        }
        return sz>2;
    }
    array<int,4> tag()const{
        array<int,4> t{};
        for(int k=1;k<=3;k++){
            u marks[256]={};
            for(int j=0;j<(1<<r);j++){
                u v=eval(j);marks[(((k&1)?v:0)^((k&2)?v>>8:0))&255]=1;
            }
            t[k-1]=accumulate(marks,marks+256,0);
        }
        sort(t.begin(),t.begin()+3);t[3]=b;return t;
    }
    // A partial map on the span is represented by its complete table.
    // Append images of pairs; membership in the old span must agree on both sides.
    bool visit(const Plane& to,u R,int fixed,u candidate,auto emit)const{
        u src[6][2],sv[6],dst[64]={};
        for(int i=0;i<r;i++){
            u t=mix2(R,at(i)&65535,8);
            src[i][0]=t&255;src[i][1]=t>>8;sv[i]=act(R,2,s[i]);
        }
        for(int i=1;i<(1<<r);i++)dst[i]=to.eval(i);
        int left[256]={},right[256]={};u dom[256]={},img[256]={};
        int n=1;
        auto pairUp=[&](u v,u w0){
            if(!v||left[v])return img[left[v]]==w0;
            if(!w0||right[w0])return false;
            for(int i=0;i<n;i++){
                dom[n+i]=dom[i]^v;img[n+i]=img[i]^w0;
                left[dom[n+i]]=n+i;right[img[n+i]]=n+i;
            }
            n*=2;return true;
        };
        auto rec=[&](auto &&self,int j,w A)->bool{
            if(j==r){
                assert(n==1<<b);
                w P=0;
                for(int i=0;i<b;i++)P|=w(img[left[1<<i]])<<(b*i);
                return emit(Map{P,A,R});
            }
            u fg=j<fixed?(1u<<j):j==fixed?candidate:0;
            for(u i=fg?fg:1;i<(fg?fg+1:1u<<r);i++){
                auto t=dst[i];
                if((t>>16)!=sv[j])continue;
                int old=n;
                if(pairUp(src[j][0],t&255)&&pairUp(src[j][1],(t>>8)&255))
                    if(self(self,j+1,A|(w(i)<<(r*j))))return true;
                while(n>old){n--;left[dom[n]]=right[img[n]]=0;}
            }
            return false;
        };
        return rec(rec,0,0);
    }
    bool equiv(const Plane& to)const{
        if(b!=to.b||r!=to.r)return false;
        for(u R:two)if(visit(to,R,-1,0,[](Map){return true;}))return true;
        return false;
    }
    pair<w,vector<Map>> chain()const{
        w order=0;
        vector<Map> gens;
        for(u R:two)if(visit(*this,R,-1,0,[&](Map h){gens.push_back(h);return true;}))order++;
        for(int i=0;i<r;i++){
            w index=0;
            for(u k=1u<<i;k<(1u<<r);k++){
                if(visit(*this,9,i,k,[&](Map h){if(k!=(1u<<i))gens.push_back(h);return true;}))index++;
            }
            assert(index>0);order*=index;
        }
        return {order,gens};
    }
};
inline ostream& operator<<(ostream& o,const Plane& p){
    o<<p.r<<" "<<p.b;
    for(int i=0;i<p.r;i++)o<<" "<<p.at(i);
    return o;
}
inline istream& operator>>(istream& in,Plane& p){
    if(in>>p.r>>p.b){
        for(int i=0;i<p.r;i++){u a;in>>a;p.x[i]=a&255;p.y[i]=(a>>8)&255;p.s[i]=a>>16;}
        assert(in);
    }
    return in;
}
}

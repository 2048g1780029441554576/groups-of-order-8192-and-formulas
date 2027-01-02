#include "achsenbasis.hpp"
#include "pack.hpp"
int main(int argc,char**argv){
    string base=argv[1];
    ifstream source(base+".bin",ios::binary),special(base+".big",ios::binary);
    ofstream out(base);assert(source&&special&&out);
    prepare(5);Pack pack;List q;
    u64 v,k=0,big=0,hist[16]{},nontr[16]{},mass=0;
    constexpr u64 group=9999360;
    while(source.read((char*)&v,8)){
        k++;int t=(v>>52)&15;u64 n=v>>56;
        assert(t>=2&&n);
        if(n==255){
            u64 h;special.read((char*)&h,8);assert(special&&(h>>32)==k);
            n=u32(h);assert(n>192);big++;
        }
        assert(group%n==0);hist[t]++;nontr[t]+=n>1;
        u64 m=group/n*(unit(t)-1)*(unit(t)-2);
        assert(!__builtin_add_overflow(mass,m,&mass));
        pack.decode(v,q);assert(pack.encode(q,t,n)==v);
        if(n>192||k%983==1){
            assert(aut_order(5,q)==n&&syzygies(5,q).size()==size_t(t));
            if(n>192){out<<k<<" 5 "<<t<<" "<<n;for(int x:q)out<<" "<<x;out<<"\n";}
        }
    }
    assert(source.eof()&&source.gcount()==0&&!special.read((char*)&v,8)&&special.eof()&&special.gcount()==0);
    out.close();assert(out);
    cout<<"Eltern "<<k<<" gross "<<big<<" Masse "<<mass<<endl;
    for(int t=2;t<16;t++)if(hist[t])cout<<t<<" "<<hist[t]<<" "<<nontr[t]<<endl;
}

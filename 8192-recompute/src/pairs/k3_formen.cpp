#include "k3_formen.hpp"
struct Database{
    map<pair<int,u64>,vector<int>> keys;
    vector<Col> reps;
    int r;u64 candidates=0;
    void put(Col b){
        candidates++;Form f(b,r);
        auto it=keys.find({f.a,f.key});
        if(it!=keys.end())for(int code:it->second){
            Form e(rotateAll(reps[code/6],code%6),r);
            if(Iso(e,f).exists())return;
        }
        int idx=reps.size();reps.push_back(b);
        for(int op=0;op<6;op++){
            Form e(rotateAll(b,op),r);
            keys[{e.a,e.key}].push_back(6*idx+op);
        }
    }
    void extend(Col b){
        int a=active(b),bound=min(8,11-r);
        if(a>bound)return;
        SpanK<u32> basis;
        for(auto x:b)if(x)assert(basis.add(x));
        vector<u32> free;
        for(int j=0;j<2;j++)for(int i=0;i<=a;i++){
            int k=9*j+(i==a?8:i);if(!basis.p[k])free.push_back(b1(k));
        }
        for(u32 i=0;i<b1(free.size());i++){
            u32 u=app(free.data(),i);
            if(u){b[r-1]=u;put(b);}
            if(a<bound){
                u32 v=b1(a);
                for(u32 x:{v,v<<9,v|(v<<9)}){b[r-1]=u|x;put(b);}
                if(a+1<bound){b[r-1]=u|v|(v<<10);put(b);}
            }
        }
    }
    u64 stab(const Col& c){
        Form f(c,r);u64 o=1;
        Iso m(f,f);
        for(int i=0;i<r;i++){
            u32 n=m.cnt[i],z=0;
            auto choices=vector<u32>(m.avail[i],m.avail[i]+n);
            m.cnt[i]=1;
            for(u32 v:choices){m.avail[i][0]=v;z+=m.exists();}
            assert(z);o*=z;m.avail[i][0]=b1(i);
        }
        int num=1;
        for(int k=1;k<6;k++){
            Form g(rotateAll(c,k),r);
            if(g.key==f.key&&Iso(g,f).exists())num++;
        }
        return o*num;
    }
    void write(const string& mode){
        bool save=!mode.empty();
        assert(!save||mode=="speichern"||mode=="pruefen");
        ofstream f;if(save)f.open((mode=="speichern"?"work/k3_K":"work/k3_probeK")+to_string(r));
        int d=min(8,11-r);U mass=0;int good=0;
        for(auto& c:reps){
            u64 o=stab(c);int a=active(c);
            U z=6;for(int i=0;i<a;i++)z*=b1(d)-b1(i);
            assert(z%o==0);mass+=z/o;
            if(fullZ(c))good++;
            if(save){
                f<<a<<" "<<o;
                for(int i=0;i<r;i++)f<<" "<<c[i];
                f<<"\n";
            }
        }
        if(save){f.close();assert(f);}
        U goal=1;
        for(int i=1;i<=r;i++){
            goal*=b1(2*d+2-r+i)-1;
            assert(goal%(b1(i)-1)==0);goal/=b1(i)-1;
        }
        cout<<r<<" "<<reps.size()<<" "<<good<<" "<<candidates<<" "<<decimal(mass)<<" "<<decimal(goal)<<" "<<cpu()<<" "<<mem()<<endl;
        assert(goal==mass);
    }
};
int main(int argc,char** argv){
    assert(argc>=2&&stoi(argv[1])>=1&&stoi(argv[1])<=6);
    vector<Col> prev(1);
    for(int r=1;r<=stoi(argv[1]);r++){
        Database next;next.r=r;
        for(auto c:prev)next.extend(c);
        next.write(argc>2?argv[2]:"");prev=move(next.reps);
    }
}

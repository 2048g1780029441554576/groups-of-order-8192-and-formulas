    // Das Präfix muss alle bereits behandelten Gleichungen erfüllen.
    static bool eval(const BP& x,u64 p){
        bool s=false;for(u64 b:x.m)if(!(b&~p))s=!s;return s;
    }
    static bool witness(const vector<BP>& eq,u64& v){
#if defined(BRUECKE) || defined(KETTEN)
        Region region;
#endif
        int score[64]{};u64 bit=0;BP rhs;bool ok=true;
        for(auto& q:eq){
            if(!q)continue;
            if(q.m.front()==0)ok=false;
            if(!q.m.back())return false;
            if(!bit&&q.degree()==1){bit=q.m.back();rhs=q^BP(bit);}
            for(u64 x:q.m){BITS(a,x)score[low(a)]++;}
        }
        if(ok){v=0;return true;}
        if(bit){
            auto e=eq;for(auto& x:e)x.sub(bit,rhs);
            if(!witness(e,v))return false;
            if(eval(rhs,v))v|=bit;
            return true;
        }
        bit=one(max_element(score,score+64)-score);
        for(int i:{1,0}){
            auto e=eq;for(auto& x:e)x.sub(bit,i?BP(0):BP());
            if(witness(e,v)){if(i)v|=bit;return true;}
        }
        return false;
    }

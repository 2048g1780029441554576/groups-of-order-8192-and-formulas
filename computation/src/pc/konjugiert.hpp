    // Nur bei vollständigem Stabilisator. Jede Klasse wirkt auf den
    // konsistenten Hebungen mit derselben Fixpunktzahl.
    void klassen(){
        int n=stabilizer.size();
        if(!full||n<6)return;
#ifndef STROM
        if(n<=256){
            fill(weights.begin(),weights.end(),0);
            byClass(n,b.d,[&](int i){return stabilizer[i].G;},
                [&](int i,u64 w){weights[i]=w;});
            return;
        }
#endif
        auto code=[&](const Matrix& m){
            u64 h=0;for(int j=0;j<b.d;j++)h=(h<<b.d)|m.col[j];
            return h;
        };
        auto product=[&](const Matrix& m,const Matrix& q){
            Matrix r;for(int j=0;j<b.d;j++)r.col[j]=m(q.col[j]);return r;
        };
        unordered_map<u64,int> ids;
        int id=-1;
        for(int i=0;i<n;i++){
            assert(weights[i]==1);
            if(stabilizer[i].is_id)id=i;
            assert(ids.emplace(code(stabilizer[i].G),i).second);
        }
        assert(id>=0);
        vector<int> gens,sub{id},rep(n);
        vector<char> seen(n);seen[id]=1;
        iota(rep.begin(),rep.end(),0);
        auto root=[&](int i){while(i!=rep[i]){rep[i]=rep[rep[i]];i=rep[i];}return i;};
        for(int i=0;i<n;i++)if(!seen[i]){
            gens.push_back(i);auto& g=stabilizer[i].G;
            auto h=g.inverse(b.d);
            for(size_t j=0;j<sub.size();j++)for(int k:gens){
                int y=ids.at(code(product(stabilizer[k].G,stabilizer[sub[j]].G)));
                if(!seen[y]){seen[y]=1;sub.push_back(y);}
            }
            for(int j=0;j<n;j++){
                int k=ids.at(code(product(product(g,stabilizer[j].G),h)));
                int a=root(j),c=root(k);if(a==c)continue;
                weights[a]+=weights[c];weights[c]=0;rep[c]=a;
            }
        }
        assert(int(sub.size())==n&&accumulate(weights.begin(),weights.end(),u64(0))==u64(n));
    }

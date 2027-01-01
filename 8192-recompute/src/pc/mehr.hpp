    if(getenv("WEIT")){
        ifstream f("work/eltern46");int id,n;u64 mass=0;int last=0;
        while(f>>id>>n){
            Parent p;p.d=4;p.id=id;p.order=10;p.q.resize(6);
            for(auto& x:p.q)f>>x;
#ifdef GEGEN
            p.t=pc_kernel(p).size();
#else
            p.t=syzygies(p.d,p.q).size();
#endif
            assert(id==++last&&n>0&&20160%n==0&&p.t<=15);mass+=20160/n;
            Key key{10,id};ord[key]=n;
            auto& v=table[key];
            for(int j=0;j<n;j++){
                vector<int> g(4);for(auto& x:g)f>>x;
                assert(f);v.emplace_back(1,g);
            }
#ifdef MITORD
            p.orderGL=n;
#endif
            if(p.t>=2)lists[{4,6}].push_back(move(p));
        }
        assert(f.eof()&&last==3566&&mass==53743987);
    }
#ifndef MITORD
    more();
#endif

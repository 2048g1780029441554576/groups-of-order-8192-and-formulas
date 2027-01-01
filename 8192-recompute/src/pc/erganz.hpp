void more(){
    if(!getenv("ELTERN"))return;
    string a=getenv("ELTERN");
    assert(a.size()==2);
    int d=a[0]-'0',e=a[1]-'0';
    assert((d+e==10&&d>=5)||a=="34");if(a=="34")lists[{d,e}].clear();
    string alt=getenv("AX")?"A":"E";ifstream f("work/"+alt+a);
    ifstream k("work/G"+(alt=="A"?"A"+a:a)+"_0");assert(f&&k);
    int id,dd,t,last=0;
    u64 n;
    while(f>>id>>dd>>t>>n){
        assert(id==++last&&d==dd&&n>0);
        Parent p;p.d=d;p.id=id;p.order=10;p.t=t;p.q.resize(e);
        for(auto& x:p.q)f>>x;
        assert(f&&t>=2);
#if defined(K3NEU) || defined(GEGEN)
        assert(int(pc_kernel(p).size())==t);
#else
        assert(int(syzygies(d,p.q).size())==t);
#endif
#ifdef MITORD
        p.orderGL=n;
#endif
        Key key{10,id};if(n>192||alt=="E")ord[key]=n;
        if(n>192){
            int m,i,j,z;u64 o;k>>m>>i>>j>>o>>z;assert(k&&m==10&&i==id&&j==d&&o==n&&z>0);
            auto& v=table[key];u64 mass=0;
            for(int j=0;j<z;j++){
                u64 w;k>>w;vector<int> g(d);for(auto& x:g)k>>x;
                assert(k&&w>0&&w<=n-mass);mass+=w;v.emplace_back(w,g);
            }
            assert(mass==n);
        }
        lists[{d,e}].push_back(move(p));
    }
    assert(f.eof()&&last>0);int extra;assert(!(k>>extra)&&k.eof());
}

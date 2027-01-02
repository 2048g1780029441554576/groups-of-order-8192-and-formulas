// Ist GL(a,2) auf den benutzten Variablen ganz enthalten, kann man
// direkt die bekannte Klassenliste verwenden. Prüfung auf Erzeugern.
vector<Move> fastClasses(const Pencil& p){
    int a=p.a;
    if(a<2||p.order%gl(a))return activeClasses(p);
    BasisK<u32> bs;
    for(int i=0;i<p.r;i++)bs.add(p.b[i],b1(i));
    auto image=[&](const MatrixK& g,int op,MatrixK& P){
        for(int i=0;i<p.r;i++){
            u32 u=rotateZ(p.b[i],op),v=0;
            for(int j=0;j<2;j++){
                u32 t=part(u,j);
                v^=(app(g.data(),t&255)^(t&256))<<(9*j);
            }
            u32 c=0;
            while(v){
                int j=lo(v);
                if(!bs.p[j])return false;
                v^=bs.p[j];c^=bs.a[j];
            }
            P[i]=c;
        }
        inverseK(P,p.r);return true;
    };
    MatrixK P{};
    for(int i=0;i<a;i++)for(int j=0;j<a;j++)if(i!=j){
        auto g=unitK(a);g[i]^=b1(j);
        if(!image(g,0,P))return activeClasses(p);
    }
    vector<Move> cls;U sum=0;
    for(int i=0;i<6;i++)if(image(unitK(a),i,P)){
        for(auto& [w,g]:spare[a]){
            assert(image(g,i,P));
            cls.push_back({g,P,i,w});inc(sum,w);
        }
    }
    assert(sum==p.order);return cls;
}

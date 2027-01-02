    void direct(const Points& T,const Plane& p,const vector<z>& basis,z cnt){
        int n=basis.size(),r=p.r;
        assert(e==r&&n<31);
        Piv<z> K;
        for(int i=0;i<n;i++)K.add(basis[i],z(1)<<i);
        struct Fast{u a[3][512]{};u operator()(u x)const{return a[0][x&511]^a[1][x>>9&511]^a[2][x>>18];}}; vector<Fast> gens;assert(n<=27);
        auto move=[&](w g,w a){
            Image im(T,g);
            vector<u> rho;
            bool id=true;
            for(z x:basis){
                z v=0;
                for(int j=0;j<r;j++){
                    w y=applyCols(im.actD,T.part(x,j));
                    for(u m=col(a,r,j);m;m&=m-1)v^=z(y)<<(T.D*bit0(m));
                }
                u b=K.coords(v);id&=(b==(1u<<rho.size()));rho.push_back(b);
            }
            if(!id){Fast g{};for(int a=0;a<3;a++)for(int x=1;x<512;x++){int j=9*a+bit0(x);if(j<n)g.a[a][x]=g.a[a][x&(x-1)]^rho[j];}gens.push_back(g);}
        };
        for(int i=p.b;i<d;i++)for(int j=0;j<d;j++)if(i!=j)move(eye(d)^(w(1)<<(i+j*d)),eye(r));
        for(auto h:p.chain().second){
            w g=eye(d);
            for(int i=0;i<p.b;i++)g^=w((1u<<i)^col(transpose(h.P,p.b),p.b,i))<<(i*d);
            move(g,h.A);
        }
        vector<bool> seen(1u<<n);
        Family family(r,T.D,basis);
        vector<u> orbit;z count=0;z tab[3][512]{};for(int a=0;a<3;a++)for(int x=1;x<512;x++){int j=9*a+bit0(x);if(j<n)tab[a][x]=tab[a][x&(x-1)]^basis[j];}
        for(u i=1;i<seen.size();i++)if(!seen[i]){
            z x=tab[0][i&511]^tab[1][i>>9&511]^tab[2][i>>18];
            if(!family.full(x))continue;
            orbit.clear();orbit.push_back(i);seen[i]=1;
            for(size_t j=0;j<orbit.size();j++)for(auto& gen:gens){
                u v=gen(orbit[j]);if(seen[v])continue;
                seen[v]=1;orbit.push_back(v);
            }
            count+=orbit.size();
            vector<int> q;
            for(int j=0;j<r;j++){
                w y=T.part(x,j);int f=0;
                for(int k=0;k<d;k++){
                    if(y&T.ev[1<<k])f^=xy(k,k);
                    for(int l=k+1;l<d;l++)if(parity(y&T.br[1<<k][l]))f^=xy(k,l);
                }
                q.push_back(f);
            }
            submit(q);
        }
        assert(count==cnt);
    }

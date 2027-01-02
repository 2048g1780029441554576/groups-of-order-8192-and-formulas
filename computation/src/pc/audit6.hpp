            if(stats.acts==29&&stats.frames==6){
                cerr<<"Prüfe "<<t<<endl;
                for(int ii=0;ii<min(u64(12),one(pop(z.vars)));ii++){
                    PC v=*this;
                    auto val=[&](const BP& y){
                        U x=0;for(auto a:y.m)if(!(a&~u64(ii)))x=~x;return x;
                    };
                    for(int j=0;j<n;j++)for(int s=0;s<n;s++){
                        v.im[j][s]=val(z.im[j][s]);
                        for(int i=0;i<=j;i++)v.rel[j][i][s]=val(z.rel[j][i][s]);
                    }
                    for(int i=0;i<M;i++)v.at(X[t][i])=big(i);
                    for(int i=0;i<a;i++){auto [j,s]=shift[t][i];v.im[j][s]|=big(M+i);}
                    for(int r=1;r<=t;r++){
                        vector<U> vs;
                        for(int w=3;w<=c-r;w++)v.triple(w,w+r,[&](U x){vs.push_back(x);});
                        v.errors(r,[&](U x,int){vs.push_back(x);});
                        int num=0;
                        auto ch=[&](BP x){
                            U rhs=val(x);
                            if(r<t&&rhs)cerr<<"Früher "<<r<<" Zeile "<<num<<endl;
                            if(r==t)rhs^=lhs[num];
                            if(rhs!=vs[num])cerr<<"Ungleich "<<r<<" Zeile "<<num<<" "<<decimal(rhs^vs[num])<<endl;
                            num++;
                        };
                        for(int w=3;w<=c-r;w++)z.triple(w,w+r,ch);
                        z.errors(r,[&](BP x,int){ch(move(x));});
                    }
                }
            }

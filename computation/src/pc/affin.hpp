#pragma once
// Affine Wirkung auf dem Lösungsraum. Spalte n ist die Translation.
namespace AffOr {
struct Mat{
    w col[36]{};
    w act(w x,int n)const{return col[n]^applyCols(col,x);}
    w dual(w x,int n)const{
        w v=0;for(int j=0;j<n;j++)if(parity(x&col[j]))v|=w(1)<<j;
        return v;
    }
    static Mat id(int n){Mat b;for(int i=0;i<n;i++)b.col[i]=w(1)<<i;return b;}
    Mat after(const Mat& b,int n)const{
        Mat c;
        for(int i=0;i<n;i++)c.col[i]=applyCols(col,b.col[i]);
        c.col[n]=act(b.col[n],n);
        return c;
    }
    Mat inverse(int n)const{
        Piv<w> k;Mat b;
        for(int i=0;i<n;i++)k.add(col[i],w(1)<<i);
        assert(k.rank==n);for(int i=0;i<n;i++)b.col[i]=k.coords(w(1)<<i);
        b.col[n]=applyCols(b.col,col[n]);return b;
    }
};
struct Gen{
    int n;
    vector<Mat> gens;
    map<pair<int,w>,Mat> transversal;
    explicit Gen(int m):n(m){}
    void put(Mat g){
        for(int i=n;i>=0;i--){
            if(g.col[i]==(i==n?0:w(1)<<i))continue;
            auto [it,ok]=transversal.try_emplace({i,g.col[i]});
            if(ok){it->second=g.inverse(n);gens.push_back(g);return;}
            g=it->second.after(g,n);
        }
    }
};
// Suche einen invarianten Teilraum im Dual. Auf diesem ist die
// Wirkung des linearen Anteils abgeschlossen. Die Werte der
// Funktionale bilden damit einen affinen Quotienten.
int findspace(const vector<Mat>& H,int n,Mat& change){
    Gauss<w,36> good;
    int target=min(n-5,11);
    for(int k=0;k<2*n&&good.rank<target;k++){
        w x=w(1)<<(k%n);
        if(k>=n)x|=w(1)<<((k+1)%n);
        Gauss<w,36> test=good;
        vector<w> q;
        if(!test.add(x))continue;
        q.push_back(x);
        for(size_t j=0;j<q.size()&&test.rank<=target+2;j++)for(auto& g:H){
            w v=g.dual(q[j],n);
            if(test.add(v))q.push_back(v);
        }
        if(test.rank<=target+2)good=test;
    }
    if(!good.rank)return 0;
    int size=good.rank,j=0;
    for(w x:good.b)if(x){
        BITS(a,x)change.col[loBit(a)]|=one(j);
        j++;
    }
    for(int i=0;i<n;i++)if(!good.b[i])change.col[i]|=one(j++);
    assert(j==n);return size;
}
struct Quick {
    u a[3][256]{},u0;
    Quick(const Mat& m,int n,int k):u0(m.col[n]&((1u<<k)-1)){
        for(int i=0;i<3;i++)for(int x=1;x<256;x++){
            int b=i*8+__builtin_ctz(x);
            if(b<k)a[i][x]=a[i][x&(x-1)]^(m.col[b]&((1u<<k)-1));
        }
    }
    u operator()(u x)const{return u0^a[0][x&255]^a[1][x>>8&255]^a[2][x>>16];}
};
struct Fiber{
    z origin=0,c[35]{};
    z operator()(w x)const{return origin^applyCols(c,x);}
};
template<class Emit>void rec(const Fiber& f,int n,const vector<Mat>& H,w weight,Emit& emit){
    assert(n>=0&&n<=34);
    if(H.empty()){
        z value=f.origin;
        for(w i=0;i<one(n);i++){if(i)value^=f.c[loBit(i)];emit(value,weight);}
        return;
    }
    if(n<=19){
        vector<Quick> q;for(auto& h:H)q.emplace_back(h,n,n);
        vector<unsigned char> seen(unit(n));vector<u> orbit;
        for(u i=0;i<unit(n);i++)if(!seen[i]){
            orbit.clear();orbit.push_back(i);seen[i]=1;
            for(size_t j=0;j<orbit.size();j++)for(auto& h:q){
                u v=h(orbit[j]);if(seen[v])continue;
                seen[v]=1;orbit.push_back(v);
            }
            emit(f(i),weight*orbit.size());
        }
        return;
    }
    Mat c;int k=findspace(H,n,c);
    if(!k){
        // Eine Untergruppe genügt, solange die volle Bahnlängensumme geprüft wird.
        assert(H.size()>1);
        auto h=H;h.pop_back();rec(f,n,h,weight,emit);return;
    }
    Mat b=c.inverse(n);
    vector<Mat> L;vector<Quick> Q;
    for(auto g:H){
        Mat h=c.after(g.after(b,n),n);
        for(int i=k;i<n;i++)assert(!(h.col[i]&(one(k)-1)));
        L.push_back(h);Q.emplace_back(h,n,k);
    }
    vector<Mat> trans(unit(k)),inv(unit(k));
    vector<unsigned char> seen(unit(k));vector<u> orbit;
    int m=n-k;Fiber ff;
    for(int i=0;i<m;i++)ff.c[i]=applyCols(f.c,b.col[i+k]);
    for(u i=0;i<unit(k);i++)if(!seen[i]){
        Gen stab(m);orbit.clear();orbit.push_back(i);seen[i]=1;
        trans[i]=inv[i]=Mat::id(n);
        for(size_t l=0;l<orbit.size();l++){
            u x=orbit[l];
            for(size_t j=0;j<L.size();j++){
                u y=Q[j](x);Mat h=L[j].after(trans[x],n);
                if(!seen[y]){
                    seen[y]=1;orbit.push_back(y);trans[y]=h;inv[y]=h.inverse(n);continue;
                }
                Mat a=inv[y].after(h,n),proj;
                w v=a.act(i,n);assert((v&(one(k)-1))==i);
                proj.col[m]=v>>k;
                for(int r=0;r<m;r++)proj.col[r]=a.col[k+r]>>k;
                stab.put(proj);
            }
        }
        ff.origin=f(b.act(i,n));
        rec(ff,m,stab.gens,weight*orbit.size(),emit);
    }
}
}

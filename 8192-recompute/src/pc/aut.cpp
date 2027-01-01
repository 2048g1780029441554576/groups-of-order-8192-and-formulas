#include "modell.hpp"
int main(int argc,char**argv){
    if(string(argv[1])=="small"){
        for(int big=0;big<2;big++){
            ifstream file(big?"work/eltern.txt":"work/klein.txt");assert(file);string line;
            while(getline(file,line)){
                istringstream f(line);int a=9,id,d,t;
                if(big)f>>id>>d>>t;else f>>a>>id>>d;
                vector<int> q;int x;while(f>>x)q.push_back(x);
                assert(f.eof()&&d+int(q.size())==a);
                if(d<2||d>7||q.size()<2)continue;
                int h=syzygies(d,q).size();if(big)assert(t==h);
                if(h<(big?2:1))continue;
                u64 o=aut_order(d,q);
                if(o<=192)continue;
                auto m=aut_matrices(d,q,true);
                cout<<"ausgabe(["<<a<<","<<id<<","<<d<<","<<o<<",[";
                for(size_t i=0;i<m.size();i++){
                    if(i)cout<<",";
                    cout<<"["<<m[i][0];for(int j=1;j<d;j++)cout<<","<<m[i][j];cout<<"]";
                }
                cout<<"]]);;\n";
            }
        }
        return 0;
    }
    int id,d,t;u64 n;int e=atoi(argv[1]);int lim=atoi(argv[2]),limit=atoi(argv[3]),count=0;
    while(cin>>id>>d>>t>>n){
        vector<int> q(e);for(auto& x:q)cin>>x;assert(cin);
        if(n<=u64(lim)||t<2)continue;
        auto mats=aut_matrices(d,q,true);
        cout<<"ausgabe(["<<d+e<<","<<id<<","<<d<<","<<n<<",[";
        bool first=true;
        for(auto& g:mats){
            if(!first)cout<<",";
            first=false;
            cout<<"["<<g[0];for(int i=1;i<d;i++)cout<<","<<g[i];cout<<"]";
        }
        cout<<"]]);;\n";if(++count==limit)break;
    }
    cerr<<"Aufträge "<<count<<endl;
}

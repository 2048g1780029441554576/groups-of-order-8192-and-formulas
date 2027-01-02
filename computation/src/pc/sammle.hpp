struct Unique{
    struct Q{
        uint16_t x[5],hash;
        unsigned prev;
    };
    static_assert(sizeof(Q)==16);
    vector<u32> head;
    deque<Q> data;
    int bits=24;
    uint64_t count=0,cmp=0;
    Unique():head(1<<24){}
    void add(const List& q){
        paare::Solver a(5,q);u64 h=a.hash();count++;
        auto& root=head[h&(unit(bits)-1)];uint16_t hi=h>>bits;
        for(u32 j=root;j;j=data[j-1].prev){
            auto& v=data[j-1];if(hi!=v.hash)continue;
            cmp++;paare::Solver other(5,List(v.x,v.x+5));
            if(a.equivalent(other))return;
        }
        Q k{};copy_n(q.data(),5,k.x);k.hash=hi;k.prev=root;
        data.push_back(k);root=data.size();
    }
    void dump(){
        cerr<<"Kandidaten "<<count<<" Tests "<<cmp<<" getrennt "<<data.size()<<endl;
        for(auto& q:data)cout.write((char*)q.x,10);
        cout.flush();assert(cout);
    }
};

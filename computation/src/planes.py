"""Use the same full-support pairs for incidence counts and for parent generation."""
from catalogue import frame,gaussian


def swap_bits(x):
    # (B0,B1,S0,S1) -> (B0,S0,B1,S1)
    assert 0<=x<1<<18
    return (x&255)|((x&65536)>>8)|((x&65280)<<1)|(x&131072)
def convert():
    for r in range(2,7):
        d=min(8,11-r)
        # r columns use at most 2r variables, including for d=8.
        source=min(7,d)
        assert d==source or 2*r<=source
        mass=count=0
        with open(f'work/sp{source}{11-source}') as f, open(f'work/k3_K{r}','w',newline='\n') as out:
            for line in f:
                order,h,b,*cols=map(int,line.split())
                if h!=r:continue
                assert len(cols)==r and 0<=b<=source and order>0
                weight,rest=divmod(6*frame(d,b),order)
                assert not rest
                mass+=weight
                count+=1
                print(b,order,*map(swap_bits,cols),file=out)
        # The omitted subspaces are contained in one of the three
        # copies of V* + F2 along a line in F2^2. They are disjoint for r>0.
        expected=gaussian(2*d+2,r)-3*gaussian(d+1,r)
        assert mass==expected,(r,d,count,mass,expected)
        print(r,d,count,mass,expected)
if __name__=='__main__':convert()

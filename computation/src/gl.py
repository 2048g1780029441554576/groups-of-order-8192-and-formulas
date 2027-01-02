"""Rational canonical classes. Extra commuting maps merge equivalent lower blocks."""
import sys
import zentral as lib
sys.stdout.reconfigure(newline='\n')
from math import prod
for n in range(1+int(sys.argv[1])):
    order=prod(2**n-2**i for i in range(n))
    mass=0
    for t in lib.types(n):
        co=lib.centralizer(t)
        assert order%co==0
        sz=order//co
        mass+=sz
        m=lib.matrix(t)[0]
        def pack(cols):
            return sum(c<<(n*i) for i,c in enumerate(cols))
        blocks=[]
        k=0
        for f,part in t:
            for a in part:
                l=(f.bit_length()-1)*a
                blocks.append((k,l,f))
                k+=l
        mats=[]
        for i,l,f in blocks:
            for j,h,g in blocks:
                if i==j or l!=h or f!=g:continue
                a=[1<<k for k in range(n)]
                for k in range(l):a[i+k]^=1<<(j+k)
                assert all(lib.act(m,lib.act(a,x))==lib.act(a,lib.act(m,x)) for x in a)
                mats.append(pack(a))
        print(n,sz,pack(m),len(mats),*mats)
    assert mass==order

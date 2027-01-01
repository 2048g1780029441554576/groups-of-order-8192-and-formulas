"""Exclusion tests from the volume on order 8192."""
def fail(p):
    d,e,h,k,l,m = (p+(0,)*6)[:6]
    checks = [
        2*e > d*(d+1), e==1 and any(x!=1 for x in p[2:]),
        h==1 and any(x!=1 for x in p[3:]), e==2 and h>3,
        d==2 and h>5, e==h==2 and k>2, d==h==2 and k>3,
        any(v==1 and w>min(d,e) for v,w in zip(p[2:],p[3:])),
        l==1 and (e==2 or (h,k)==(2,1)) and m>1,
        any(w>(d+1)*v for v,w in zip(p[1:],p[2:]))]
    return next((i for i,x in enumerate(checks,1) if x),0)

def compositions(n):
    if n==0:
        yield ()
    for i in range(1,n+1):
        for p in compositions(n-i):
            yield (i,)+p


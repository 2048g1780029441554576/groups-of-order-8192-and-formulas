from itertools import combinations
def ok(p):
    q=list(p)+[0]*8;d,e,h,k=q[:4];n=len(p)
    return not(e>d*(d+1)//2 or e==1 and any(x!=1 for x in p[2:]) or h==1 and any(x!=1 for x in p[3:]) or e==2 and h>3
      or d==2 and h>5 or e==2 and h==2 and k>2 or d==2 and h==2 and k>3
      or any(p[i]==1 and p[i+1]>min(d,e) for i in range(2,n-1))
      or q[4]==1 and (e==2 or (h,k)==(2,1)) and q[5]>1 or any(p[i+1]>(d+1)*p[i] for i in range(1,n-1)))
def profile(n):
    for m in range(1,n+1):
        for c in combinations(range(1,n),m-1):
            x=(0,)+c+(n,);p=tuple(x[i+1]-x[i] for i in range(m))
            if ok(p):yield p

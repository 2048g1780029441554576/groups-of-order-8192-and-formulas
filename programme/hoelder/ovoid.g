# GAP 4.15.1, grp/suzuki.gi, permutation construction of Sz(8).
SizeScreen([1000000,40]);;
f:=GF(8);;
v:=ImmutableVector(f,One(f)*[1,0,0,0]);;
w:=ImmutableVector(f,One(f)*[0,0,0,1]);;
pts:=[v];;
for a in f do for b in f do
    Add(pts,NormedRowVector(ImmutableVector(f,[a^6+a*b+b^4,b,a,One(f)])));
od;od;
Sort(pts);;
sigma:=PermList(List(pts,u->Position(pts,List(u,x->x^2))));;
S:=SuzukiGroup(IsPermGroup,8);;
Assert(0,Order(sigma)=3 and not sigma in S and S^sigma=S);
i:=Position(pts,v);; j:=Position(pts,w);;
Assert(0,i^sigma=i and j^sigma=j and i<>j);
B:=Stabilizer(S,i);; R:=PCore(B,2);; T:=Stabilizer(B,j);;
Assert(0,Size(T)=7 and Size(R)=64 and R^sigma=R and T^sigma=T);
Assert(0,IsTransitive(R,Difference([1..65],[i])) and Size(B)=7*64 and Size(S)=65*64*7);
# Automorphisms fixing two points preserve R and T.
C:=Centre(R);; nat:=NaturalHomomorphismByNormalSubgroup(R,C);;
Assert(0,Size(C)=8 and IsElementaryAbelian(C) and IsElementaryAbelian(Image(nat)));
Assert(0,DerivedSubgroup(R)=C and FrattiniSubgroup(R)=C);
t:=GeneratorsOfGroup(T)[1];;
# A nonzero vector generates each of the two irreducibles. Distinguish
# the irreducible cubic polynomials by the relation t^3+t+1.
u:=First(R,x->not x in C);; z:=First(C,x->not IsOne(x));;
Assert(0,not Image(nat,u^t*u^-1)=One(Image(nat)) and z^t<>z);
Assert(0,((u^(t^3)*u^t*u) in C)<>IsOne(z^(t^3)*z^t*z));
L:=Concatenation([One(R)],Filtered(Elements(R),x->not IsOne(x)));;
indexR:=x->Position(L,x)-1;;
Print("T=",List(L,x->indexR(x^GeneratorsOfGroup(T)[1])),"\n");
Print("F=",List(L,x->indexR(x^sigma)),"\n");
Print("M=",List(L,x->List(L,y->indexR(x*y))),"\n");
Print("OK\n"); QUIT;

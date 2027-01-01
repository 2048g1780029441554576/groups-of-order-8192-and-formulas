if LoadPackage("smallgrp")<>true then Error("SmallGrp");fi;
SizeScreen([4096,30]);;
familie:=function(n)
  local i,g,p,x,y,d,v,rows,a,b,c;
  for i in [1..NumberSmallGroups(2^n)] do
    g:=SmallGroup(2^n,i);
    p:=FrattiniSubgroup(g);
    if not IsTrivial(p) and IsCentral(g,p) and Exponent(p)=2 then
      x:=MinimalGeneratingSet(g);
      y:=Pcgs(p);
      d:=Length(x);
      v:=List(x,r->r^2);
      for a in [1..d] do
        for b in [a+1..d] do Add(v,Comm(x[b],x[a])); od;
      od;
      rows:=TransposedMat(List(v,r->ExponentsOfPcElement(y,r)));
      Print(n," ",i," ",d);
      for c in rows do Print(" ",Sum([1..Length(c)],j->c[j]*2^(j-1))); od;
      Print("\n");
    fi;
  od;
end;;
for n in [2..8] do familie(n); od;
Print("DONE\n"); QUIT;

if LoadPackage("smallgrp")<>true then Error("SmallGrp");fi;
SizeScreen([4096,30]);;
xt:=List([0..127],u->List([0..127],v->Sum([0..6],j->(RemInt(QuoInt(u,2^j)+QuoInt(v,2^j),2))*2^j)));;
convert:=function(v)
  local p,vec,i;
  vec:=[0];
  for i in v do Append(vec,List(vec,x->xt[x+1][i+1])); od;
  return PermList(vec{[2..Length(vec)]});
end;;
ausgabe:=function(row)
  local n,id,d,order,gens,H,cs,cl,g,j;
  n:=row[1];id:=row[2];d:=row[3];order:=row[4];gens:=row[5];
  H:=Group(List(gens,convert));
  if Size(H)<>order then Error("group size");fi;
  cs:=ConjugacyClasses(H);
  Print(n," ",id," ",d," ",order," ",Length(cs),"\n");
  for cl in cs do
    g:=Representative(cl);
    Print(Size(cl));for j in [0..d-1] do Print(" ",(2^j)^g);od;Print("\n");
  od;
end;;

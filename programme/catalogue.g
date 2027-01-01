LoadPackage("smallgrp");;
SizeScreen([4096,24]);;
Kennung:=function(R)
 return JoinStringsWithSeparator(List([2..Length(R)],i->LogInt(Index(R[i-1],R[i]),3)),",");
end;;
Eichung:=function(n,p)
 local o,i,g,s,u,a,t,r,h,d,k,f;
 o:=3^n*p; if o>2000 or p=3 or not IsPrimeInt(p) then Error("Ordnung");fi;
 d:=rec();
 for i in [1..NumberSmallGroups(o)] do
   g:=SmallGroup(o,i); s:=SylowSubgroup(g,p); u:=SylowSubgroup(g,3);
   f:="";
   if IsNormal(g,s) then
      a:=Index(u,Centralizer(u,s)); r:=PCentralSeries(u,3);
      t:=Concatenation("B",String(a));
   else
      h:=PCore(g,3); a:=Index(u,h); r:=PCentralSeries(h,3);
      t:=Concatenation("H",String(a));
      f:=List(r,x->Size(Centralizer(x,s)));
      f:=JoinStringsWithSeparator(List([2..Length(f)],j->LogInt(f[j-1]/f[j],3)),",");
   fi;
   k:=JoinStringsWithSeparator([t,Kennung(r),f],";");
   if not IsBound(d.(k)) then d.(k):=0;fi;d.(k):=d.(k)+1;
 od;
 for k in SortedList(RecNames(d)) do Print(n,";",p,";",k,";",d.(k),"\n");od;
end;;
if not IsBound(bound) then bound:=2000; fi;
Print("n;p;term;profile;fixed;count\n");
for n in [0..6] do
    for p in [2..QuoInt(bound,3^n)] do
        if p<>3 and IsPrimeInt(p) then Eichung(n,p); fi;
    od;
od;
QUIT;

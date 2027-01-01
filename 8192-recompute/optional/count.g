if LoadPackage("anupq","=3.4.0")<>true then Error("ANUPQ 3.4.0 fehlt"); fi;
if LoadPackage("smallgrp")<>true then Error("SmallGrp fehlt"); fi;
SizeScreen([4000,100]);;
ANUPQData.binary:=PQAdresse;;
Alle:=function(g,klasse,schritte)
local p,a,b,datei,z,rows;
 datei:=Filename(ANUPQData.tmpdir,"class_totals");
 if IsExistingFile(datei) then RemoveFile(datei); fi;
 p:=PqStart(g); PqPCover(p:Prime:=2,ClassBound:=klasse);
 PqPGSupplyAutomorphisms(p:PcgsAutomorphisms:=true);
 a:=PqPGConstructDescendants(p:ClassBound:=klasse+Length(schritte),StepSize:=schritte,CapableDescendants:=true,PcgsAutomorphisms:=IsEmpty(ANUPQDataRecord(p).autMats));
 PqQuit(p);
 rows:=[];
 if IsExistingFile(datei) then
  for z in SplitString(StringFile(datei),"\n") do
   if z<>"" then
    b:=List(SplitString(z," "," "),Int);
    if b[1]<>Length(rows)+1 then Error("Reihenfolge"); fi;
    Add(rows,b);
   fi;
  od;
 fi;
 if a<>Sum(rows,y->y[3]) then Error("Zählersumme"); fi;
 return List([1..Length(schritte)],function(i) if i<=Length(rows) then return rows[i][2]; else return 0; fi; end);
end;;
Lauf:=function(n,ids,schritte) local i,g,t;
 for i in ids do g:=SmallGroup(2^n,i); t:=Runtime();
  if PClassPGroup(g)<>2 then Error("Klasse"); fi;
  Print("OK ",i," ",JoinStringsWithSeparator(List(Alle(g,2,schritte),String)," "),"\n"); od;
 Print("Ende\n"); end;;
Roots:=function(d,e)
 local ids,n,j,g;
 n:=2^(d+e); ids:=[];
 for j in [1..NumberSmallGroups(n)] do
  g:=SmallGroup(n,j);
  if PClassPGroup(g)=2 and Size(FrattiniSubgroup(g))=2^e then Add(ids,j);fi;
 od;
 if Length(ids)=0 then Error("missing roots");fi;
 Print("ROOTS ",JoinStringsWithSeparator(List(ids,String)," "),"\n");
 return ids;
end;;

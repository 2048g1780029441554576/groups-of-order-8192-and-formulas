# Invariant 3-spaces in the space of forms A with transpose(A^sigma)=A.
# Rows act on the right, sigma squares each entry.
if LoadPackage("smallgrp")=fail then Error("requires SmallGrp");fi;
CheckSpaces := function(test)
    local f,q,sigma,pairs,basis,r,i,j,a,b,t,coord,image,gens,frob,points,
          perm,unit,linear,full,fix,cl,h,x,n,e,counts,sizes,classes,index;
    f:=GF(4); q:=Z(4);
    sigma:=m->List(m,row->List(row,z->z^2));
    pairs:=Combinations([1..3],2);
    basis:=[];
    for i in [1..3] do
        a:=NullMat(3,3,f); a[i][i]:=q^0; Add(basis,a);
    od;
    for r in pairs do
        i:=r[1]; j:=r[2];
        for t in [q^0,q] do
            a:=NullMat(3,3,f); a[i][j]:=t; a[j][i]:=t^2; Add(basis,a);
        od;
    od;
    coord:=function(m)
        local d,u,w,z;
        d:=DiagonalOfMat(m);
        for u in pairs do
            z:=m[u[1]][u[2]]; w:=z+z^2;
            Append(d,[z+w*q,w]);
        od;
        return d;
    end;
    image:=g->List(basis,m->coord(TransposedMat(sigma(g))*m*g));
    gens:=List(GeneratorsOfGroup(GL(3,4)),image);
    frob:=List(basis,m->coord(sigma(m)));
    points:=AsSSortedList(GF(2)^9);
    perm:=m->PermList(List(points,y->PositionSorted(points,y*m)));
    unit:=IdentityMat(9,GF(2));
    linear:=Group(List(gens,perm));
    full:=ClosureGroup(linear,perm(frob));
    if Size(linear)<>60480 or Size(full)<>120960 then Error("group");fi;
    # Counts for the primary types of total dimension three.
    fix:=function(g)
        local m,u,a1,a2,a3,d2,d3,e3,res;
        m:=List(unit,y->points[PositionSorted(points,y)^g]);
        u:=m+unit;
        a1:=9-RankMat(u);
        a2:=RankMat(u)-RankMat(u^2);
        a3:=RankMat(u^2)-RankMat(u^3);
        d2:=(9-RankMat(m^2+m+unit))/2;
        d3:=(9-RankMat(m^3+m+unit))/3;
        e3:=(9-RankMat(m^3+m^2+unit))/3;
        res:=(2^a1-1)*(2^a1-2)*(2^a1-4)/168;
        if a1>=2 then res:=res+2^(a1-2)*(2^(a1-1)-1)*(2^a2-1);fi;
        if a3>0 then res:=res+2^(a1+a2-2)*(2^a3-1);fi;
        res:=res+(2^a1-1)*(4^d2-1)/3+(8^d3+8^e3-2)/7;
        if not IsInt(res) then Error("integrality");fi;
        return res;
    end;
    Print("orders ",Size(linear)," ",Size(full)," identity ",fix(One(full)),"\n");
    if test then return;fi;
    counts:=[0,0]; sizes:=[0,0]; classes:=[0,0];
    for cl in ConjugacyClasses(full) do
        h:=Representative(cl); index:=2;
        if h in linear then index:=1;fi;
        classes[index]:=classes[index]+1;
        counts[index]:=counts[index]+Size(cl)*fix(h);
        sizes[index]:=sizes[index]+Size(cl);
    od;
    Print("classes ",classes," sizes ",sizes," fixed sums ",counts,"\n");
    Print("orbits ",Sum(counts)/Size(full)," ",counts[1]/Size(linear),"\n");
    if counts<>[45*60480,41*60480] or sizes<>[60480,60480] then Error("totals");fi;
end;;
CheckSpaces(false);
QUIT;

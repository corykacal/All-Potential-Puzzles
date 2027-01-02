Read("tri.g");
seen:=[];;
for d in [34..280] do
  for i in [1..NrPrimitiveGroups(d)] do
    G:=PrimitiveGroup(d,i);
    if Size(G)>10^10 then continue; fi;
    if IsSolvableGroup(G) then continue; fi;
    S:=Socle(G); if not IsSimpleGroup(S) then continue; fi;
    id:=[Size(G),IsomorphismTypeInfoFiniteSimpleGroup(S).name,Length(ConjugacyClasses(G))];
    if id in seen then continue; fi; Add(seen,id);
    if PositionSublist(id[2],"A(1,")<>fail then continue; fi;  # skip L2(q)
    t0:=Runtime();
    r:=SearchG(G,Concatenation(String(d),":",Name(G)));
    Print(d," ",Name(G)," ",id[2]," size ",Size(G)," tests ",r[1]," {3,8}: ",r[2]," ms ",Runtime()-t0,"\n");
  od;
od;
QUIT;

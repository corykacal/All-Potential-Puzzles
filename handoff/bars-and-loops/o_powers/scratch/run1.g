Read("tri.g");
for d in [5..33] do
  for i in [1..NrPrimitiveGroups(d)] do
    G:=PrimitiveGroup(d,i);
    if IsSolvableGroup(G) or Size(G)>10^8 then continue; fi;
    S:=Socle(G); if not IsSimpleGroup(S) then continue; fi;
    t0:=Runtime();
    r:=SearchG(G,Concatenation(String(d),":",Name(G)));
    Print(d," ",Name(G)," size ",Size(G)," tests ",r[1]," {3,8} solutions ",r[2]," ms ",Runtime()-t0,"\n");
  od;
od;
QUIT;

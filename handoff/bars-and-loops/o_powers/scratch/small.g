LoadPackage("smallgrp");;
# groups allowed as quotients: finite subgroups of SO(3) or SU(2)
IsRot:=function(Q) local n,id,k,D;
  n:=Size(Q);
  if IsCyclic(Q) then return true; fi;
  if IdGroup(Q) in [IdGroup(AlternatingGroup(4)),IdGroup(SymmetricGroup(4)),IdGroup(AlternatingGroup(5)),IdGroup(SL(2,3)),[48,28],[120,5]] then return true; fi;
  if n mod 2=0 and n>=4 and IdGroup(Q)=IdGroup(DihedralGroup(n)) then return true; fi;
  if n mod 4=0 and n>=8 and IdGroup(Q)=IdGroup(DicyclicGroup(n)) then return true; fi;
  return false; end;;
for n in [2..32] do
  bad:=[];
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i);
    I:=G;
    for N in NormalSubgroups(G) do if IsRot(G/N) then I:=Intersection(I,N); fi; od;
    if Size(I)>1 then Add(bad,[i,StructureDescription(G)]); fi;
  od;
  Print(n,": ",Length(bad)," of ",NrSmallGroups(n)," "); if Length(bad)<12 then Print(bad); fi; Print("\n");
od;
QUIT;

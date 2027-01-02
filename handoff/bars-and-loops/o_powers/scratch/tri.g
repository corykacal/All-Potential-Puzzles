LoadPackage("primgrp");;
# search for three conjugate involutions b,r0,r1 with b*r_t of order dividing 3 for t in P
P:=[0,1,3,8,30];;
SearchG:=function(G,name)
  local cl,c,b,CB,S,S3,ords,sig,reps,C,N,t,inv,orbs,S0,r0,r1,X,rt,ok,cnt,res,r,tt,o,x,hits,sset,k3,lst,y,tot,K;
  res:=[];
  cl:=Filtered(ConjugacyClasses(G),c->Order(Representative(c))=2);
  k3:=Filtered(ConjugacyClasses(G),c->Order(Representative(c))=3);
  tot:=0;
  for c in cl do
    b:=Representative(c); CB:=Centralizer(G,b);
    # find orbit reps of r with (b r)^3=1, r in class c, r<>b : via sigma
    orbs:=[];
    for o in k3 do
      sig:=Representative(o);
      N:=Normalizer(G,Group(sig)); C:=Centralizer(G,sig);
      if Size(N)=Size(C) then continue; fi;
      # involutions inverting sig, up to C-conjugacy
      for y in ConjugacyClasses(N) do
        x:=Representative(y);
        if Order(x)=2 and sig^x=sig^-1 and x in c then
          t:=RepresentativeAction(G,x,b);
          # r = x*sig  conjugated so x->b
          r:=(x*sig)^t;
          Add(orbs,r);
          # N-class could split under C? N=C u xC, x itself in N so N-classes = C-classes of x (x commutes with x)
        fi;
      od;
    od;
    if Length(orbs)=0 then continue; fi;
    S:=[]; for r in orbs do S:=Concatenation(S,AsList(Orbit(CB,r))); od;
    S:=Set(S);
    for r0 in orbs do
      for r1 in S do
        if r1=r0 then continue; fi;
        X:=r1*r0;  # r_t = X^t r0
        tot:=tot+1;
        if (b*X^3*r0)^3=() then
          if (b*X^8*r0)^3=() then
            hits:=Filtered([0..Order(X)-1],s->(b*X^s*r0)^3=());
            if not (2 in hits or Order(X)<=2) then
              Add(res,[Order(X),hits]);
              K:=Group(b,r0,r1);
              if (b*X^30*r0)^3=() then Print("FOUND ",name," ordX ",Order(X)," hits ",hits," size ",Size(K)," ",[b,r0,r1],"\n"); fi;
            fi;
          fi;
        fi;
      od;
    od;
  od;
  return [tot,Collected(res)];
end;;

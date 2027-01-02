f:=FreeGroup("x","y","h");; x:=f.1;; y:=f.2;; h:=f.3;; z:=(x*y)^-1;;
m:=12;;
g:=f/[x^m,y^m,z^m,h^2,Comm(y,h),x^3*y^4*z^3*y^-1*h^-1];;
Print("abelian invariants ",AbelianInvariants(g),"\n");
for n in [2..9] do
  l:=LowIndexSubgroupsFpGroup(g,n);;
  Print("index<=",n,": ",Length(l)," ",Runtime(),"\n");
od;
good:=[];;
for s in l do
  a:=FactorCosetAction(g,s);;
  if not IsOne(Image(a,g.3)) then
    Add(good,[Index(g,s),Image(a,g.1),Image(a,g.2),Image(a,g.3)]);
  fi;
od;
Print(Length(good),"\n");
for q in good{[1..Minimum(6,Length(good))]} do Print(q,"  size ",Size(Group(q[2],q[3])),"\n"); od;
QUIT;

# the group of the note for C3, lengths [0,t1,t2], torsion relators of X,Y,Z left out (any finite quotient has some m)
run:=function(t1,t2,n)
  local f,x,y,h,z,g,l,good,s,a,q,i;
  f:=FreeGroup("x","y","h"); x:=f.1; y:=f.2; h:=f.3; z:=(x*y)^-1;
  g:=f/[h^3,Comm(y,h),x^(t1-1)*y^t1*z^(t1-1)*y^-1*h^-1,x^(t2-1)*y^t2*z^(t2-1)*y^-1*h^-2];
  l:=LowIndexSubgroupsFpGroup(g,n);
  good:=[];
  for s in l do
    a:=FactorCosetAction(g,s);
    if not IsOne(Image(a,g.3)) then Add(good,[Index(g,s),Image(a,g.1),Image(a,g.2),Image(a,g.3)]); fi;
  od;
  Print("C3 lengths 0 ",t1," ",t2," index<=",n,": ",Length(l)," subgroups, ",Length(good)," keep h, ms ",Runtime(),"\n");
  SortBy(good,q->q[1]);
  for i in [1..Minimum(4,Length(good))] do q:=good[i]; Print(q," orders ",Order(q[2])," ",Order(q[3])," ",Order(q[2]*q[3])," size ",Size(Group(q[2],q[3],q[4])),"\n"); od;
end;
run(4,12,8); run(4,6,8);
run(4,12,10); run(4,6,10);
QUIT;

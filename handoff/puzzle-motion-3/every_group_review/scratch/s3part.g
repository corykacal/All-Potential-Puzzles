# S3 with only the elements 1,a,b requested at 0,4,6
f:=FreeGroup("x","y","a","b");; x:=f.1;; y:=f.2;; a:=f.3;; b:=f.4;; z:=(x*y)^-1;;
g:=f/[a^2,b^2,(a*b)^3,Comm(y,a),Comm(y,b),x^3*y^4*z^3*y^-1*a^-1,x^5*y^6*z^5*y^-1*b^-1];;
for n in [6..10] do
 l:=LowIndexSubgroupsFpGroup(g,n);; good:=[];;
 for s in l do p:=FactorCosetAction(g,s); if not IsOne(Image(p,g.3*g.4)) then Add(good,[Index(g,s),Image(p,g.1),Image(p,g.2),Image(p,g.3),Image(p,g.4)]); fi; od;
 Print("S3 part index<=",n," ",Length(l)," good ",Length(good)," ms ",Runtime(),"\n");
 if Length(good)>0 then SortBy(good,q->q[1]); Print(good[1]," size ",Size(Group(good[1]{[2..5]})),"\n"); break; fi;
od;
QUIT;

# In the note's own group for C2 (lengths 0,4, m=12): orders of X, Y, Z and of U = <Y> x <h> in all actions on at most 9 points together
f:=FreeGroup("x","y","h");; x:=f.1;; y:=f.2;; h:=f.3;; z:=(x*y)^-1;;
g:=f/[x^12,y^12,z^12,h^2,Comm(y,h),x^3*y^4*z^3*y^-1*h^-1];;
l:=LowIndexSubgroupsFpGroup(g,9);;
ox:=1;;oy:=1;;oz:=1;; acts:=[];;
for s in l do a:=FactorCosetAction(g,s);; ox:=Lcm(ox,Order(Image(a,g.1)));; oy:=Lcm(oy,Order(Image(a,g.2)));; oz:=Lcm(oz,Order(Image(a,g.1*g.2)));; Add(acts,a); od;
Print("orders of X,Y,Z seen: ",ox," ",oy," ",oz,"\n");
# which elements y^i h^j die in every action
dead:=[];; for i in [0..11] do for j in [0,1] do if ForAll(acts,a->IsOne(Image(a,g.2)^i*Image(a,g.3)^j)) then Add(dead,[i,j]); fi; od; od;
Print("elements Y^i h^j of U that die in all of them: ",dead,"\n");
QUIT;

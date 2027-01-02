f:=FreeGroup("x","y");; x:=f.1;; y:=f.2;; z:=(x*y)^-1;;
g:=f/[x^3*y^3*z^3,x^8*y^8*z^8];;
l:=LowIndexSubgroupsFpGroup(g,8);;
big:=[];;
for s in l do a:=FactorCosetAction(g,s);; h:=Image(a);; if not IsAbelian(h) then AddSet(big,[Size(h),Index(g,s)]); fi; od;
Print("nonabelian images up to index 8: ",big,"\n");
lines:=SplitString(StringFile("flat_words.txt"),"\n");;
for s in l do a:=FactorCosetAction(g,s);; if not IsAbelian(Image(a)) then
  X:=Image(a,g.1);; Y:=Image(a,g.2);;
  w:=List(lines,t->EvalString(ReplacedString(ReplacedString(t,"x","X"),"y","Y")));;
  Print("size ",Size(Image(a)),": all translations commute ",ForAll(w,u->ForAll(w,v->u*v=v*u)),", orders ",List(w,Order)," X,Y commute ",X*Y=Y*X,"\n");
fi; od;
QUIT;

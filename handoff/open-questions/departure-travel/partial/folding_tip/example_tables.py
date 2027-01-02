"""Tables of Betti numbers after every activation for the examples in fold_tip_over.md. Run from the folder that contains lab."""
import sys; sys.path.insert(0,'.')
from lab.fold_tip_over import *
def table(L,a,times,model):
    evs=sorted({round(t,7) for d in times for t in d.values() if t is not None})
    for e in evs: print('   ',round(e,6),betti(model(e+1e-5)))
for L,a in (((1,1,1,.12),.125),((.6,.6,.85),1.0),((.6,.6,.9),1.0),((.7,.9),1.1),((1,.12),.125)):
    T=tip_times(L,a); W=whole_times(L,a)
    print(L,a); print(' tip'); table(L,a,(T,),lambda b:set(signed(T,b)))
    print(' whole',first_extra(L,a)); table(L,a,W,lambda b:whole_model(W,b))
    print('  body',W[0]);print('  flat',W[1]);print('  filled',W[2])

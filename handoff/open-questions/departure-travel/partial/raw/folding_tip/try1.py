import sys,time; sys.path.insert(0,'.')
from lab.fold_tip_over import *
t=time.time()
for L,a in (((1,.7),1.1),((1,.7),.99),((.7,.9),1.1)):
    print(L,a,tip_times(L,a), two_link_edge(*L,a))
    for b in (1,2,3,4):
        print(' T',b,lattice_plays(tip_clear(L,a),4,3,2,b),direction_betti(2,tip_clear(L,a),b*pi/4,400) if b<4 else '',time.time()-t)
    if L[1]<a<=sum(L):
        print(whole_times(L,a),first_extra(L,a),flat_first(*L,a))
        for b in (1,2,3,4):
            print(' H',b,lattice_plays(whole_clear(L,a),4,3,2,b),direction_betti(2,whole_clear(L,a),b*pi/4,400) if b<4 else '',time.time()-t)

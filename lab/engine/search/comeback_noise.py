# Comeback. How often printing errors spoil the verdict. Run: python comeback_noise.py
import numpy as np
from comeback import *
rng=np.random.default_rng(7); C=cells((0,)); P=perms(7); q=np.array([c[0] for c in C]); r=np.array([c[1] for c in C])
xy=np.stack([q+r*.5,r*np.sqrt(3)/2],1); W=np.array((0,3,7,9,10,11,12)); M=W[P]; V=M@xy; d=np.hypot(*V.T); ans=P[d<1e-9]; near=P[(d>1e-9)&(d<1.01)]; T=20000
def run(u,a,wheel,merr,play,drag,own):
    def t(p):
        w=W[p]*u*(1+merr*rng.normal(size=(T,7))); pos=xy*a+rng.uniform(-play,play,(T,7,2)); m=(w[...,None]*pos).sum(1)+rng.normal(0,own,(T,2)); return np.hypot(*m.T)
    tot=u*W.sum()+wheel; lim=tot*drag; A=np.concatenate([t(p) for p in ans]); B=np.concatenate([t(p) for p in near])
    print(f'unit {u} g, bays {a} mm, wheel {wheel} g, mass error {merr*100:.1f}%, play {play} mm, drag arm {drag} mm: answer rests anywhere {100*(A<lim).mean():.1f}%, one-step impostor rests anywhere {100*(B<lim).mean():.1f}%')
run(1.7,30,75,.01,.4,.2,7); run(1.7,30,75,.005,.2,.2,5); run(2.0,32,80,.005,.2,.2,5); run(2.0,32,80,.01,.2,.2,5)
# easy goal: an arrow on the wheel comes to rest upright when the pull points to its tail within 10 degrees
for deg in (0,30,90): 
    arrow=np.array([np.cos(np.radians(deg)),np.sin(np.radians(deg))]); c=(V@-arrow)/np.where(d>0,d,1); print('arrow at',deg,'deg: share of positions where it settles upright within 10 deg: %.1f%%'%(100*((c>np.cos(np.radians(10)))&(d>1)).mean()))
print('tall-short heights (21 mm tower on a 1.8 g foot, 4.3 g/cm) for 1.7 g units:',[round((w*1.7-1.8)/4.3*10) for w in W[1:]],'mm')

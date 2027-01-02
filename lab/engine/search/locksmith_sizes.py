# Locksmith. Stroke, rail and groove sizes that survive 0.2 mm errors. Run: python locksmith_sizes.py
# choose stroke / rail height so that (1) wrong peg is stopped, (2) ramp carries peg past the click even with the key shoved away,
# (3) rails on BOTH faces at once never squeeze the key, (4) rail never scrapes the groove floor. Errors +/-0.2 mm on each dimension.
import itertools, math
rec=.5; collar=1.2; cover=1.2; clear=.3; ph=6.0; t=math.tan(math.radians(30))
def worst(stroke,rail,G):
    T=stroke+collar+2*cover+2*G; peg=T-2*rec-stroke; slot=T+2*clear; w=[9,9,9,9]
    for er,ep,ek in itertools.product((-.2,0,.2),repeat=3):
        c=(slot+ek-T)/2; r=rec-ep/2
        far=rail+er-2*c                      # reach when the key is shoved right away from this rail (that is what the push does)
        w[0]=min(w[0],far-r); w[1]=min(w[1],far-r-stroke/2)
        w[2]=min(w[2],(rec+stroke-ep/2)-(rail+er-c))   # both faces at once: key is centred by the two rails
        w[3]=min(w[3],G-(rail+er))
    return T,peg,slot,w
best=[]
for s10 in range(30,46,2):
    for r10 in range(32,50):
        for g10 in range(r10+3,r10+6):
            T,peg,slot,w=worst(s10/10,r10/10,g10/10)
            if w[2]>=.05 and w[3]>=.1: best.append((round(w[1],2),-T,s10/10,r10/10,g10/10,round(peg,1),round(slot,1),[round(x,2) for x in w]))
best.sort(reverse=True)
seen=set()
for b in best:
    if b[2] in seen: continue
    seen.add(b[2]); print("stroke %.1f rail %.1f groove %.1f -> key %.1f thick, peg %.1f, slot %.1f | worst: stops wrong peg %.2f, past click %.2f, both-side squeeze gap %.2f, floor gap %.2f | block width %.0f, cell pitch ~%.0f"%(b[2],b[3],b[4],-b[1],b[5],b[6],*b[7],4*b[6]+15,(b[3]-clear)/t+ph-.6))

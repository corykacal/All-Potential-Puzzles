import sys
import latchkey as L
from latchkey import *
def crit(way,state,walls,h,**kw): return critical(lambda mu:test(way,state,walls,h,mu,T=.35,**kw),lo=.05,hi=1.2,steps=6)
four=[("along","in","both"),("back","in","both"),("across","in","both"),("along","out","both"),("back","out","both"),("across","out","frontover")]
print("name |"," | ".join(" ".join(k[:2]) for k in four),flush=True)
def row(name,ring=RING,**kw):
    out=[]
    for w,s,k in four:
        if k=="frontover" and kw.get("collar"): k="both"
        out.append("%.2f"%crit(w,s,k,(ring-g+3) if s=="in" else ring+g-3,ring=ring,**kw))
    print(name,"|"," | ".join(out),"%.0fs"%(time.time()-t0),flush=True)
row("as built")
row("ring middle 6 lower",ring=RING-6)
row("ring middle 11 lower",ring=RING-11)
for R in (10,14,18): row("skirt radius %d on the wall tops"%R,collar=(R,g+5.3))
row("skirt 14, pushed 11 lower",ring=RING-11,collar=(14,g+5.3))
row("skirt 18, pushed 11 lower",ring=RING-11,collar=(18,g+5.3))

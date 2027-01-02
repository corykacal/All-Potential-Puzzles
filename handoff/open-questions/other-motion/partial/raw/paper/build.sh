#!/bin/bash
# usage: build.sh parts... ; makes PaperLayers.lean and checks it against Motion
cd /root/work/paper
python3 - "$@" <<'P'
import sys,re
t=open('H.lean').read()+"\nnamespace PaperLayers\n\nopen Motion\n"
for f in sys.argv[1:]:
    s=open(f).read()
    a=s.index("namespace PaperLayers")+len("namespace PaperLayers")
    b=s.index("\nend PaperLayers")
    s=s[a:b].replace("open Motion (Listed)\n","")
    t+="\n"+s.strip("\n")+"\n"
names=re.findall(r"^theorem (folded_iff|two_not_enough|shown_iff|held_shows|alone_iff|end_squares|band_frozen|every_direction|balanced|few_say_nothing|folding_small)\b",t,re.M)
t+="\nend PaperLayers\n\n"+"".join(f"#print axioms PaperLayers.{n}\n" for n in names)
open('PaperLayers.lean','w').write(re.sub(r"\n{3,}","\n\n",t))
P
export PATH=/opt/lean/lean-4.12.0-linux/bin:$PATH
cat /root/work/lib/Motion.lean PaperLayers.lean > /tmp/paper_full.lean
python3 -c "[print('long',i,len(l)) for i,l in enumerate(open('PaperLayers.lean').read().split(chr(10)),1) if len(l)>100]" 
lean -j1 /tmp/paper_full.lean 2>&1 | cut -c1-500 | head -${LINES_MAX:-60}

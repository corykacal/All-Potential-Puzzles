import sys,os

for f in sys.argv[2:]:
    for l in open(f):
        if l.startswith("import "): continue
        out+=l
    out+="\n"
open(sys.argv[1],'w').write(out)

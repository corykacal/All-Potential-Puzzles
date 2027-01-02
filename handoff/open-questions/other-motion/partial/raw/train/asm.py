a=open('A.lean').read(); b=open('B.lean').read()
i=a.rindex("end Trains")
import os
h=open('H.lean').read() if os.path.exists('H.lean') else ''
ax=a[i:].rstrip()+"\n#print axioms Trains.turns_iff\n"
full=h+a[:i]+b+ax
open('Trains.lean','w').write(full); open('T.lean','w').write("import Motion\n"+full)

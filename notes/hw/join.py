# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# join.py: puts the finished pieces into the proof file
import sys
S="<notes>/hw/"
p="proofs/HiddenWork.lean"
t=open(p,encoding="utf-8").read()
mark=sys.argv[1]           # text before which the pieces go
add="\n\n".join(open(S+f,encoding="utf-8").read().strip("\n") for f in sys.argv[2:])
i=t.index(mark)
t=t[:i]+add+"\n\n"+t[i:]
open(p,"w",encoding="utf-8",newline="\n").write(t)

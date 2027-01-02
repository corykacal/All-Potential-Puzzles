# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# usage: sub.py FILE SPEC   SPEC holds blocks "<<<\nold\n===\nnew\n>>>"
import sys,io,re
p=sys.argv[1]; s=io.open(p,encoding='utf-8',newline='').read(); t=io.open(sys.argv[2],encoding='utf-8',newline='').read()
for a,b in re.findall(r"<<<\n(.*?)\n===\n(.*?)\n?>>>",t,re.S):
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
io.open(p,'w',encoding='utf-8',newline='').write(s)

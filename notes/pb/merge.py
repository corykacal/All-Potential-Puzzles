# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys,re
repo,pb=sys.argv[1],sys.argv[2]
path=repo+"/proofs/PrintedBox.lean"
s=open(path,encoding='utf-8').read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
def body(name):
    t=open(pb+"/"+name+".lean",encoding='utf-8').read()
    t=t.split("open GridMotion (Continuum Glide Walk Step solids cells)\n",1)[1]
    t=re.sub(r"#print axioms \w+\n\n?","",t)
    t=t.rsplit("end PrintedBox",1)[0]
    return t.strip("\n")
names=sys.argv[3:]
if "section Box" not in s:
    rep("/-! ## The closed box -/\n\nvariable {n N","/-! ## The closed box -/\n\nsection Box\n\nvariable {n N")
    rep("/-! ## Real places -/\n","end Box\n\n/-! ## Real places -/\n")
new="\n\n".join(body(x) for x in names)
anchor=[x for x in ("Straight","Meaning","Assembly","Final") if "end "+x+"\n\n#print axioms legal_grid" in s][0]
rep("end "+anchor+"\n\n#print axioms legal_grid","end "+anchor+"\n\n"+new+"\n\n#print axioms legal_grid")
open(path,'w',encoding='utf-8',newline='\n').write(s)

# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import subprocess, sys, os, time
def g(*a, inp=None): return subprocess.run(["git",*a],input=inp,capture_output=True).stdout
c=sys.argv[1]; base=c+"^1"
names=[n.decode("utf-8") for n in g("diff","--name-only","-z","--no-renames",base,c).split(b"\0") if n]
def blobs(rev):
    d={}
    for line in g("ls-tree","-r","-z",rev).split(b"\0"):
        if line:
            meta,name=line.split(b"\t",1); d[name.decode("utf-8")]=meta.split()[2].decode()
    return d
S,B,H,R=blobs(c),blobs(base),blobs("HEAD"),blobs("origin/main")
hist={}
for line in g("log","--all","--raw","--no-abbrev","--no-renames","-z","--format=","--","*").split(b"\0"):
    if line.startswith(b":"): p=line.split(); hist.setdefault(p[3].decode(),1); hist.setdefault(p[2].decode(),1)
lost=[];same=0;committed=0;newer=[];deleted=[]
for n in names:
    s=S.get(n); w=None
    if os.path.exists(n): w=g("hash-object",n).decode().strip()
    if s is None:
        (deleted.append(n) if w else None); continue
    if s==w: same+=1; continue
    if s in hist or s==R.get(n): committed+=1; continue
    if w in (B.get(n),H.get(n),R.get(n),None): lost.append((n,w is None))
    else: newer.append(n)
print("changed in",c,":",len(names),"| same now:",same,"| content is in some commit:",committed,"| changed again since:",len(newer),"| had been deleted there, back now:",len(deleted))
print("MISSING NOW AND IN NO COMMIT:",len(lost))
for n,x in lost: print("  ",n,"(file gone)" if x else "")
print("changed again since:",*newer[:12])

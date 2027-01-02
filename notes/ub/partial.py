# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# stage only the lines about one Lean file in the shared index files
import subprocess,sys
def git(*a,inp=None): return subprocess.run(['git',*a],input=inp,capture_output=True,check=True).stdout
def head(p): return git('show','HEAD:'+p).decode('utf-8')
def work(p): return open(p,encoding='utf-8',newline='').read()
def stage(p,text):
    mode=git('ls-files','-s','--',p).decode().split()[0]
    h=git('hash-object','-w','--stdin',inp=text.encode('utf-8')).decode().strip()
    git('update-index','--cacheinfo',f'{mode},{h},{p}')
name,entry=sys.argv[1:3]
# one row of lean.csv
p='index/lean.csv'; h=head(p); w=work(p); nl='\r\n' if '\r\n' in h else '\n'
w=w.replace('\r\n','\n'); hh=h.replace('\r\n','\n')
row=[l for l in w.split('\n') if l.startswith(name+',')][0]
ls=hh.split('\n'); i=[k for k,l in enumerate(ls) if l.startswith(name+',')]
if i: ls[i[0]]=row
else: ls.insert(len(ls)-1,row)
stage(p,nl.join(ls))
# one entry of theorems.md
p='index/theorems.md'; h=head(p); w=work(p); nl='\r\n' if '\r\n' in h else '\n'
def part(t):
    a=t.index('### '+entry+'\n'); b=min([x for x in (t.find('\n### ',a),t.find('\n## ',a)) if x>0] or [len(t)]); return a,b
w=w.replace('\r\n','\n'); hh=h.replace('\r\n','\n'); a,b=part(w); c,d=part(hh)
stage(p,(hh[:c]+w[a:b]+hh[d:]).replace('\n',nl))

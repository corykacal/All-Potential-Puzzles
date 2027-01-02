import sys; sys.path.insert(0,'/tmp/w/work_G/lab')
import raw_types as R, raw_types_holes as H
from itertools import product
def show(name,p):
    f,g=R.fingerprint(p); comp,gr=R.components(g.out)
    print(name,'n',f['positions'],'L',f['shortest'],'sol',f['solutions'],'num',f['number'],'dead',f['dead_ends'],'loops',f['loops_raw'],f['loops'],'scc',len(gr),'cb',f['comebacks'],'F/B',f['ahead'],f['behind'],'fair',f['fair'],'|',H.kind(f))
def snap(n,rule):
    def moves(s):
        for i in range(n):
            if not s[i]: yield (i,1),i,s[:i]+(1,)+s[i+1:]
            elif rule(s,i): yield (i,0),i,s[:i]+(0,)+s[i+1:]
    return R.Puzzle('s','s',(1,)*n,{(0,)*n},moves)
ring=lambda s,i: i==0 or s[i-1] and not any(s[:i-1])
near=lambda s,i: i==0 or s[i-1]
for n in (2,3,4,5,6):
    show(f'snap ring {n}',snap(n,ring)); show(f'snap near {n}',snap(n,near))
# start = only the last on
for n in (2,3,4,5):
    for nm,r in (('ring',ring),('near',near)):
        q=snap(n,r); q.start=(0,)*(n-1)+(1,); show(f'last only {nm} {n}',q)

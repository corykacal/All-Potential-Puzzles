# Trial merge in the current directory, a throwaway copy of the library, followed by its own checks.
import os,re,sys
s=open('/home/user/swarm/curvature_rule/INTEGRATE.md').read()
part=lambda a,b: s[s.index('## ('+a+')'):s.index('## ('+b+')') if b else s.index('## Correction')]
blk=lambda p: re.search(r'~~~(?:csv)?\n(.*?)~~~',p,re.S).group(1)
def after(path,key,text):
    t=open(path).read(); assert key in t,(path,key)
    i=t.index(key); j=t.find('\n### ',i+5); j=len(t) if j<0 else j+1
    k=t.find('\n## ',i); j=min(j,k+1) if k>0 else j
    open(path,'w').write(t[:j]+text+'\n'+t[j:])
after('index/theorems.md','### idle_loop\n',blk(part('a','b')))
t=open('index/lean.csv').read().rstrip('\n').split('\n'); t.append(blk(part('b','c')).strip()); t[1:]=sorted(t[1:],key=str.lower); open('index/lean.csv','w').write('\n'.join(t)+'\n')
open('research/families.csv','a').write(blk(part('c','d')))
after('index/known.md','### quillen_fibre\n',blk(part('d','e')))
t=open('research/README.md').read().split('\n'); i=[k for k,l in enumerate(t) if 'universal/guide_limit.md)' in l and l.startswith('|')][0]; t[i+1:i+1]=blk(part('e','f')).strip().split('\n'); open('research/README.md','w').write('\n'.join(t))
t=open('research/open_questions.md').read().split('\n'); i=[k for k,l in enumerate(t) if 'Idle loops in the small machine' in l][0]; t[i+1:i+1]=blk(part('f','g')).strip().split('\n'); open('research/open_questions.md','w').write('\n'.join(t))
after('index/dead_ends.md','### no_idle_loops_by_pairs\n',blk(part('g','')))
sys.path.insert(0,'lab')
import index
files=sorted(os.path.relpath(os.path.join(d,f),'.') for d,_,fs in os.walk('.') for f in fs if '__pycache__' not in d)
index.tracked=lambda: files
index.committed=lambda: set(files)
os.chdir('/')
index.relink()
try: index.check()
except SystemExit as e: print('ISSUES',e)

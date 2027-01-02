import re,csv,io,shutil
base='/home/user/swarm/curvature_rule_review/'; T=base+'scratch/trial/'
I=open(base+'INTEGRATE.md').read()
def block(after):
    i=I.index(after); i=I.index('~~~',i); i=I.index('\n',i)+1; j=I.index('~~~',i); return I[i:j].rstrip('\n')
shutil.copy(base+'research/curvature_rule.md',T+'research/universal/curvature_rule.md')
shutil.copy(base+'research/curvature_rule_review.md',T+'research/universal/curvature_rule_review.md')
for f in ('curvature_rule_review.py','test_curvature_rule_review.py'): shutil.copy(base+'lab/'+f,T+'lab/'+f)
p=T+'index/theorems.md'; s=open(p).read()
def entry(name):
    i=s.index('### %s\n'%name); j=s.find('\n### ',i+5); return i,(len(s) if j<0 else j+1)
for n in ('median_machine','double_crossing','bridge_gates','graph_part','root_walls'):
    i,j=entry(n); e=s[i:j]; e2=e.replace('- status: written','- status: reviewed')
    e2=re.sub(r'(- where: .*)',r'\1; research/universal/curvature_rule_review.md',e2); assert e!=e2
    for tag,key in (('In `median_machine`','median_machine'),('In `double_crossing`\n','double_crossing'),('In `bridge_gates`','bridge_gates')):
        if key==n:
            for line in block(tag).split('\n'):
                f=line.split(':')[0]; old=[l for l in e2.split('\n') if l.startswith(f+':')]; assert len(old)==1,(n,f); e2=e2.replace(old[0],line)
    s=s[:i]+e2+s[j:]
i,j=entry('bridge_gates'); s=s[:j]+block('New entries, after `bridge_gates`')+'\n\n'+s[j:]
open(p,'w').write(s)
p=T+'research/families.csv'; L=open(p).read().split('\n'); new=block('## (c)').split('\n')
for r in csv.reader(new): assert len(r)==14,(len(r),r)
k=[i for i,l in enumerate(L) if l.startswith('two_gates_least,')]; assert len(k)==1
L[k[0]:k[0]+1]=new; open(p,'w').write('\n'.join(L))
p=T+'index/known.md'; s=open(p).read(); i=s.index('### median_graphs\n'); j=s.index('\n### ',i+5)+1; s=s[:j]+block('## (d)')+'\n\n'+s[j:]; open(p,'w').write(s)
p=T+'research/README.md'; s=open(p).read(); old=[l for l in s.split('\n') if 'Is a forbidden corner the only reason' in l]; assert len(old)==1; s=s.replace(old[0],block('## (e)')); open(p,'w').write(s)
p=T+'research/open_questions.md'; s=open(p).read(); a,b=block('## (f)').split('\n')
for key,row in (('[Hidden loops on five and six switches]',a),('[Is the double crossing the last cause?]',b)):
    old=[l for l in s.split('\n') if key in l]; assert len(old)==1; s=s.replace(old[0],row)
open(p,'w').write(s)
p=T+'index/dead_ends.md'; s=open(p).read(); i=s.index('### wall_graphs_with_loops'); s=s[:i]+block('## (g)')+'\n\n'+s[i:]; open(p,'w').write(s)
print('merged')

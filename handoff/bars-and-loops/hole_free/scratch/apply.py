"""Apply INTEGRATE.md to the scratch copy and check every row."""
import re,csv,io,subprocess,shutil
from pathlib import Path
S=Path('/home/user/swarm/hole_free');R=S/'scratch/copy'
t=(S/'INTEGRATE.md').read_text()
sec={m.group(1):m.group(0) for m in re.finditer(r'(?ms)^## \((\w)\).*?(?=^## \(|\Z)',t)}
def entries(x): return {m.group(1):m.group(0).rstrip()+'\n' for m in re.finditer(r'(?ms)^### (\w+)\n.*?(?=^### |\Z)',x)}
# move the files
H=R/'handoff/universal-research/hole_free'
def git(*a): subprocess.run(['git',*a],cwd=R,check=True,capture_output=True)
for f in H.glob('research/*.md'): git('mv',str(f),str(R/'research/universal'/f.name))
for f in H.glob('lab/*.py'): git('mv',str(f),str(R/'lab'/f.name))
print(subprocess.run(['python3','-B','lab/index.py','--relink'],cwd=R,capture_output=True,text=True).stdout[-300:])
for f in S.glob('research/*.md'):
    x=f.read_text().replace('](../lab/','](../../lab/');(R/'research/universal'/f.name).write_text(x)
for f in S.glob('lab/*.py'): shutil.copy(f,R/'lab'/f.name)
# theorems
p=R/'index/theorems.md';x=p.read_text();new=entries(sec['a']);old=entries(x)
last=None
for k,v in new.items():
    if k in old: x=x.replace(old[k].rstrip(),v.rstrip())
for k,v in new.items():
    if k not in old: x=x.replace(new['small_cubes'].rstrip(),new['small_cubes'].rstrip()+'\n\n'+v.rstrip()) if False else x
add='\n\n'.join(v.rstrip() for k,v in new.items() if k not in old)
x=x.replace(new['small_cubes'].rstrip(),new['small_cubes'].rstrip()+'\n\n'+add);p.write_text(x)
# known, dead ends
for s,f in (('d','known.md'),('g','dead_ends.md')):
    p=R/'index'/f;x=p.read_text().rstrip()+'\n\n'+'\n\n'.join(v.rstrip() for v in entries(sec[s]).values())+'\n';p.write_text(x)
# families
rows=re.search(r'~~~\n(.*?)~~~',sec['c'],re.S).group(1)
p=R/'research/families.csv';r=list(csv.reader(io.StringIO(p.read_text())));h=r[0];ids={x[0] for x in r[1:]}
for row in csv.reader(io.StringIO(rows)):
    assert len(row)==len(h),(len(row),row)
    d=dict(zip(h,row));assert d['id'] not in ids,d['id'];ids.add(d['id'])
    assert d['find'] in (R/'research'/d['note']).read_text(),d
for row in csv.reader(io.StringIO(rows)):
    for k in row[-1].split(): assert k in ids,k
p.write_text(p.read_text().rstrip('\n')+'\n'+rows)
# questions
p=R/'research/open_questions.md';x=p.read_text().split('\n')
i=[k for k,l in enumerate(x) if l.startswith('| [Every graph from bars without loose walls]')];assert len(i)==1
x[i[0]:i[0]+1]=re.search(r'~~~\n(.*?)~~~',sec['f'],re.S).group(1).rstrip().split('\n');p.write_text('\n'.join(x))
# readme
p=R/'research/README.md';x=p.read_text().split('\n')
i=[k for k,l in enumerate(x) if 'What does one-dimensional motion rule out?' in l]
x[i[0]+1:i[0]+1]=re.search(r'~~~\n(.*?)~~~',sec['e'],re.S).group(1).rstrip().split('\n');p.write_text('\n'.join(x))
git('add','-A')

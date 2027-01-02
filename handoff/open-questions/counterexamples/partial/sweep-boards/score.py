import csv,re,collections,glob,os
os.chdir('.')
R=list(csv.DictReader(open('research/families.csv')))
L=list(csv.DictReader(open('index/lean.csv')))
idx=collections.defaultdict(int)
txt={f:open(f).read() for f in ['index/theorems.md','index/known.md','index/dead_ends.md','research/open_questions.md']}
cov=open('audit/lean_coverage.md').read()
back=collections.Counter()
for r in R:
    for t in r['related'].split(): back[t]+=1
# notes linking
notes=collections.Counter()
for f in glob.glob('research/**/*.md',recursive=True):
    t=open(f).read()
    for m in set(re.findall(r'\(([^)#]*?\.md)',t)):
        p=os.path.normpath(os.path.join(os.path.dirname(f),m))
        if p!=f: notes[p]+=1
out=[]
for r in R:
    if r['evidence']!='proof': continue
    d=r['note'].split('/')[0]
    if d not in('boards','gates','puzzles'): continue
    f='research/'+r['note']
    t=open(f).read()
    lean=re.findall(r'(\w+)\.lean',t)
    ix=sum(len(re.findall(r'\b'+r['id']+r'\b',v)) for v in txt.values())
    out.append((back[r['id']]+ix,notes[f],r['id'],r['note'],sorted(set(lean)),r['result'],r['limit'],r['family']))
out.sort(reverse=True)
print(len(out))
for o in out: print(*o[:5],'|',o[7],'|',o[5],'|',o[6],sep=' ; ')

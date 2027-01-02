# dry run of INTEGRATE.md on a copy of the library
import re,sys
I=open('/home/user/swarm/every_group_review/INTEGRATE.md').read()
def entries(part):
    return re.findall(r'^### (\w+)\n((?:- .*\n)+)',part,re.M)
sec={k:v for k,v in re.findall(r'^## \((\w)\)[^\n]*\n(.*?)(?=^## |\Z)',I,re.M|re.S)}
def put(path,part,replace=()):
    s=open(path).read()
    for name,body in entries(part):
        block=f'### {name}\n{body}'
        m=re.search(rf'^### {name}\n(?:- .*\n)+',s,re.M)
        if m: s=s[:m.start()]+block+s[m.end():]; print('replaced',name)
        else: s=s.rstrip('\n')+'\n\n'+block; print('added',name)
    open(path,'w').write(s)
put('index/theorems.md',sec['a']); put('index/dead_ends.md',sec['g'])
known=sec['d']; put('index/known.md',known)
s=open('index/known.md').read(); m=re.search(r'^### virtual_haken\n(?:- .*\n)+',s,re.M); b=m[0]
for key in ('says','use'):
    new=re.search(rf'^- {key}: .*$',known,re.M)[0]; b=re.sub(rf'^- {key}: .*$',lambda _:new,b,flags=re.M)
s=s[:m.start()]+b+s[m.end():]; open('index/known.md','w').write(s)
rows=re.search(r'```\n(.*?)```',sec['c'],re.S)[1].strip().split('\n')
s=open('research/families.csv',encoding='utf-8-sig').read().rstrip('\n').split('\n')
for r in rows:
    i=r.split(',')[0]; assert r.count(',')==13,(i,r.count(','))
    hit=[k for k,l in enumerate(s) if l.startswith(i+',')]
    if hit: s[hit[0]]=r; print('row replaced',i)
    else: s.append(r); print('row added',i)
open('research/families.csv','w').write('\n'.join(s)+'\n')
def row(path,start,new):
    L=open(path).read().split('\n'); k=[i for i,l in enumerate(L) if l.startswith(start)]; assert len(k)==1,(start,len(k)); L[k[0]]=new; open(path,'w').write('\n'.join(L))
row('research/README.md','| Does every finite group have a table',re.search(r'```\n(.*?)\n```',sec['e'],re.S)[1])
row('research/open_questions.md','| [How many slots does a table in one pass need?]',re.search(r'```\n(.*?)\n```',sec['f'],re.S)[1])
# the sentence replacements, old text must exist
for path,old in (('research/words/pass_gap.md','With arbitrary controls a written proof, which awaits a second reading, gives [every finite group](every_group.md) a table.'),
 ('research/words/power_barrier.md','When the lengths other than 0 and 1 are multiples of 4'),
 ('research/words/two_quaternions.md','Whether every finite group has such a table is the subject of [a general theorem](every_group.md). Its proof awaits a second reading and gives no slots to write down.'),
 ('research/open_questions.md','The [square complex](words/every_group.md) for free lengths does not apply, because 3 = 3 + 0 + 0 gives a triangle in a link.')):
    print(path,open(path).read().count(old))

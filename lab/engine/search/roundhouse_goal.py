# Roundhouse. Positions and depth of both example boards. Run: python roundhouse_goal.py
import roundhouse as yard, collections
for lab,caps,L,cars,h in [('3,3,3 / table 2 / cars 1,1,2,2',(3,3,3),2,(1,1,2,2),(0,'db',(None,'','ca'))),('2,2,1 / table 3 / cars 2,1,2,1',(2,2,1),3,(2,1,2,1),(0,'ca',(None,'bd','')))]:
    succ,S=yard.graph(caps,L,cars); ln=dict(zip('abcdefgh',cars))
    def place(x):
        a,cor,sd=x; full=list(sd); full[a]=cor; o={}
        for i,s in enumerate(full):
            p=0
            for c in s: o[c]=(i,p); p+=ln[c.lower()]
        return o
    d=yard.bfs(succ,h); hp=place(h); goals=[u for u in d if place(u)==hp]
    e={g:0 for g in goals}; q=collections.deque(goals)
    while q:
        u=q.popleft()
        for v in succ(u):
            if v not in e: e[v]=e[u]+1; q.append(v)
    far=[u for u in e if e[u]==max(e.values())]
    arr=len({tuple(sorted(place(u).items())) for u in d})
    print(lab,'| positions',len(d),'| different parkings',arr,'| goal positions',len(goals),'| deepest to "all cars parked right"',max(e.values()),'turns, mean %.1f'%(sum(e.values())/len(e)),'| hardest starts',len(far),far[0])

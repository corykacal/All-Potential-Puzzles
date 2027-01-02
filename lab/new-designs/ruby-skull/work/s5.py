from s3 import *
for m in (6167,6173,6175):
    A=board(m);S,far=full(A)
    print('==',m,sum(map(len,A.values()))//2)
    st=(('bl','br'),(1,1))
    g=lambda s:s[0]==('EL','ER')
    for b in itertools.product((0,1),repeat=2):
        st=(('bl','br'),b); r=explore(st,lambda s:moves(s,A),g)
        rt=[]
        for (u,v) in r['route']:
            if rt and rt[-1][-1]==u: rt[-1].append(v)
            else: rt.append([u,v])
        print(b,r['states'],r['shortest'],'dead',r['dead'],'sols',r['shortest_solutions'],'careless',careless(st,lambda s:moves(s,A),g,tries=60),len(rt),' | '.join('-'.join(x) for x in rt))
    # no bones
    for name,G2 in (('no bones',{}),('only A',{k:v for k,v in G.items() if v[1]==0}),('only B',{k:v for k,v in G.items() if v[1]==1})):
        r=explore((('bl','br'),(1,1)),lambda s:moves(s,A,G2),g); print(name,r['shortest'])
    # single ruby: can one alone reach any eye?

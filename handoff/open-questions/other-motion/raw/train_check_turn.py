import itertools,sys
def trees(n):
    seen=set()
    for par in itertools.product(*[range(i) for i in range(1,n)]):
        adj=[set() for _ in range(n)]
        for i,p in enumerate(par,1): adj[i].add(p);adj[p].add(i)
        def canon(v,f): return '('+''.join(sorted(canon(w,v) for w in adj[v] if w!=f))+')'
        c=min(canon(v,-1) for v in range(n))
        if c not in seen: seen.add(c); yield adj
def depth(adj,x,y):
    return 1+max([depth(adj,y,z) for z in adj[y] if z!=x],default=0)
bad=tot=turn=0
for n in range(2,10):
  for adj in trees(n):
    for k in range(1,5):
      def ext(p):
        return [p] if len(p)==k+1 else [q for w in adj[p[-1]] if w not in p for q in ext(p+(w,))]
      S=[p for v in range(n) for p in ext((v,))]   # p[0] engine
      comp={}
      for s in S:
        if s in comp: continue
        st=[s];comp[s]=s
        while st:
          p=st.pop()
          for h in adj[p[0]]-{p[-1]}:
            if h not in p[:-1]:
              q=(h,)+p[:-1]
              if q not in comp: comp[q]=s;st.append(q)
          for h in adj[p[-1]]-{p[0]}:
            if h not in p[1:]:
              q=p[1:]+(h,)
              if q not in comp: comp[q]=s;st.append(q)
      good={comp[s] for s in S if sum(depth(adj,s[0],y)>=k for y in adj[s[0]])>=3}
      for s in S:
        tot+=1
        r=comp[s]==comp[s[::-1]]
        turn+=r
        if r!=(comp[s] in good):
          bad+=1
          if bad<8: print(n,k,adj,s,r)
print(tot,turn,bad)

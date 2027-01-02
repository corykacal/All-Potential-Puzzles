"""Counterweight marks: least number of marked sites, own model. Splits list; sites = spokes 1..n, ring rows 1..n (or directed rows)."""
import itertools,sys,time
def world(splits,directional):
    """returns start ids, edges by state: list of (label, site or None, next), verdict at stop states"""
    ids={};adj=[];ver=[];todo=[]
    def sid(s):
        if s not in ids: ids[s]=len(ids);adj.append([]);ver.append(None);todo.append(s)
        return ids[s]
    starts=[sid((i,'S',('pre',))) for i in range(len(splits))]
    while todo:
        s=todo.pop();i,pos,m=s;p,q=splits[i];n=p+q;cap=n-1;u=ids[s]
        nxt=lambda v:v+1 if v not in(p,n) else (1 if v==p else p+1)
        prv=lambda v:v-1 if v not in(1,p+1) else (p if v==1 else n)
        if pos=='S': adj[u].append(('gate',None,sid((i,'H',('hub',0,False)))));continue
        if pos=='E': ver[u]=m==('win',);continue
        if pos=='H':
            win=m[0]=='hub' and m[1]==0 and m[2]
            adj[u].append(('exit',None,sid((i,'E',('win',) if win else ('lose',)))))
            for v in range(1,n+1):
                if m[0]=='hub' and v==1: mm=('earn',0,m[1])
                elif m[0]=='hub' and v==n: mm=('spend',0,m[1])
                else: mm=('dead',)
                adj[u].append(('spoke',('s',v),sid((i,v,mm))))
            continue
        L=p if m[0]=='earn' else q
        good=m[0]!='dead' and m[1]==L
        adj[u].append(('spoke',('s',pos),sid((i,'H',('hub',m[2],True) if good else ('dead',)))))
        for v,row,d in((nxt(pos),pos,'+'),(prv(pos),prv(pos),'-')):
            mm=('dead',)
            if m[0]=='earn' and d=='+' and m[1]<p and m[2]+1<=cap: mm=('earn',m[1]+1,m[2]+1)
            if m[0]=='spend' and d=='-' and m[1]<q and m[2]>=1: mm=('spend',m[1]+1,m[2]-1)
            adj[u].append(('ring',('r',row,d) if directional else ('r',row),sid((i,v,mm))))
    return starts,adj,ver
def works(W,mark):
    starts,adj,ver=W
    A=[{} for _ in adj]
    for u,es in enumerate(adj):
        for l,s,v in es: A[u].setdefault((l,s in mark),[]).append(v)
    seen=set();st=[]
    for a in starts:
        for b in starts: seen.add((a,b));st.append((a,b))
    while st:
        a,b=st.pop()
        if ver[a] is not None and ver[b] is not None and ver[a]!=ver[b]: return False
        for k,xs in A[a].items():
            ys=A[b].get(k)
            if ys:
                for x in xs:
                    for y in ys:
                        t=(x,y) if x<=y else (y,x)
                        if t not in seen: seen.add(t);st.append(t)
    return True
def least(splits,directional,mx,need=()):
    n=sum(splits[0]);W=world(splits,directional)
    S=[('s',v) for v in range(1,n+1)]+([('r',v,d) for v in range(1,n+1) for d in '+-'] if directional else [('r',v) for v in range(1,n+1)])
    for k in range(mx+1):
        g=[c for c in itertools.combinations(S,k) if works(W,set(c))]
        if g:return k,len(g),g[:2]
    return None
t=time.time()
def both(name,W,marks): print(name,works(W,set(marks)),round(time.time()-t,1),flush=True)
print('n6 [3,3] plain',least([(3,3)],False,5),round(time.time()-t),flush=True)
print('n6 [3,3] directed',least([(3,3)],True,4),round(time.time()-t),flush=True)
print('n8 [3,5] plain',least([(3,5)],False,4),round(time.time()-t),flush=True)
print('n8 [5,3] plain',least([(5,3)],False,4),round(time.time()-t),flush=True)
print('n8 both plain up to 4',least([(3,5),(5,3)],False,4),round(time.time()-t),flush=True)
for sp,name in(([(3,5),(5,3)],'n8'),([(3,7),(5,5),(7,3)],'n10')):
    n=sum(sp[0])
    both(name+' five marks',world(sp,False),[('s',1),('s',n),('r',1),('r',2),('r',n-1)])
    both(name+' directed four',world(sp,True),[('s',1),('s',n),('r',1,'+'),('r',n-1,'-')])
both('n10 q>=5 four',world([(3,7),(5,5)],False),[('s',1),('s',10),('r',1),('r',8)])

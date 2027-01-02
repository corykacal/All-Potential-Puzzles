import itertools,sys
def views(g):
    for s in (g,g[::-1]):
        for i in range(6): yield s[i:]+s[:i]
def ok(g,H,coin=True):
    for v in views(g):
        a,b,c,d,e,f=v
        lo,hi=min(b,f),max(b,f)
        if a+lo>H+1 or (a+lo==H+1 and a<=hi): return False
        if coin:
            if a==f and a+min(b,e)>H: return False
            if b==f and f+min(c,e)>H: return False
            if a==d and b==e and (a+b)//2+min(c,f)>H: return False
    return True
def lay(n,H):
    for g in itertools.product(range(1,H+1),repeat=5):
        pass
def gen(n,H):
    # near extremal only: two small, four large; brute by recursion with pruning
    out=set()
    def rec(g,rem):
        i=len(g)
        if i==5:
            if g[0]<=rem<=H:
                v=g+(rem,)
                if v==min(views(v)) and ok(v,H): out.add(v)
            return
        for d in range(max(g[0],rem-H*(5-i)),min(H,rem)+1):
            if i>=2:
                lo,hi=min(g[i-2],d),max(g[i-2],d); m=g[i-1]
                if m+lo>H+1 or (m+lo==H+1 and m<=hi): continue
            rec(g+(d,),rem-d)
    for a in range(1,H+1): rec((a,),n-a)
    return sorted(out)
if __name__=="__main__":
    for H in range(4,13):
        for n in range(4*H-4,4*H+5):
            r=gen(n,H)
            if r: print(H,n-4*H,len(r),[tuple(x if x<=H//2 else 'h-%d'%(H-x) for x in g) for g in r] if H in(7,12) else '')

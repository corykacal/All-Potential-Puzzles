import sys; sys.path.insert(0,'..')
from itertools import combinations
from math import comb
from sat import solve, check
def solutions(n):
    """all profile multisets on ranks 1..n at minimum width, as dicts"""
    W=comb(n,n//2); mand={r for r in range(1,n+1) if comb(n,r)==W}
    types=[t for k in range(n+1) for t in combinations(range(1,n+1),k) if mand<=set(t)]
    out=[]
    def rec(i,left,need,cur):
        if i==len(types):
            if left==0 and not any(need.values()): out.append(dict(cur))
            return
        t=types[i]
        for k in range(min([left]+[need[r] for r in t])+1):
            nd=dict(need)
            for r in t: nd[r]-=k
            rec(i+1,left-k,nd,cur+([(t,k)] if k else []))
    rec(0,W,{r:comb(n,r) for r in range(1,n+1)},[])
    return out
if __name__=='__main__':
    for n in range(1,6):
        S=solutions(n); print('/-- Chain partitions for %d label%s. -/'%(n,'' if n==1 else 's')); print(f'def table{n} : List (List (List Nat)) := [')
        rows=[]
        for s in S:
            # drop rank n, solve, then append full set to a chain of the right profile
            red={};top=None
            for t,k in s.items():
                if n in t:
                    top=t[:-1]; assert k==1
                    red[t[:-1]]=red.get(t[:-1],0)+1
                else: red[t]=red.get(t,0)+k
            if n==1: ch=[(1,)]
            elif n==2: ch=[(1,3),(2,)]
            else:
                ch=solve(n,red); check(n,red,ch)
                j=next(i for i,c in enumerate(ch) if tuple(bin(x).count('1') for x in c)==top); ch[j]=ch[j]+(2**n-1,)
            rows.append('  ['+', '.join('['+', '.join(map(str,c))+']' for c in ch)+']')
        print(',\n'.join(rows)+']\n')
        print(n,len(S),file=sys.stderr)

import itertools, sys
class Board:
    """free[i][t][j]: set of heights wheel i leaves free for bar j at click t."""
    def __init__(s, top, free, ring=None): s.top, s.free, s.ring = top, free, ring or [True]*len(free)
    def half(s):
        out=[]
        for f, r in zip(s.free, s.ring):
            row=[]
            for t, c in enumerate(f):
                row.append(c)
                if t+1 < len(f) or r: row.append([a & b for a, b in zip(c, f[(t+1) % len(f)])])
            out.append(row)
        return Board(s.top, out, s.ring)
    def room(s, pos, j): return frozenset.intersection(*(frozenset(s.free[i][t][j]) for i, t in enumerate(pos)))
    def fall(s, pos, hs, g):
        out=[]
        for j, h in enumerate(hs):
            r=s.room(pos, j)
            while 0 <= h+g <= s.top and h+g in r: h += g
            out.append(h)
        return tuple(out)
    def fits(s, i, t, hs): return all(h in s.free[i][t][j] for j, h in enumerate(hs))
    def moves(s, x, lag):
        pos, hs, g = x
        yield pos, s.fall(pos, hs, -g), -g
        for i in range(len(pos)):
            n=len(s.free[i])
            for d in (1, -1):
                todo=[(pos[i], hs)]; seen=set()
                for t, h in todo:
                    u=t+d
                    if s.ring[i]: u %= n
                    elif not 0 <= u < n: continue
                    if not s.fits(i, u, h): continue
                    p=pos[:i]+(u,)+pos[i+1:]; e=s.fall(p, h, g)
                    yield p, e, g
                    for m in (itertools.product(*[range(a, b+g, g) for a, b in zip(h, e)]) if lag else [e]):
                        if (u, m) not in seen: seen.add((u, m)); todo.append((u, m))
    def bfs(s, start, lag, goal=None):
        D={start: 0}; todo=[start]; par={start: None}
        for x in todo:
            if goal and goal(x):
                path=[x]
                while par[path[-1]]: path.append(par[path[-1]])
                return D[x], path[::-1]
            for y in s.moves(x, lag):
                if y not in D: D[y]=D[x]+1; par[y]=x; todo.append(y)
        return (None, None) if goal else D
A=frozenset({0,1,2})
def family(N, ring=True):
    nb=N+2; X, Y=N, N+1
    def row(**k): pass
    def click(block): return [A-frozenset(block.get(j, ())) for j in range(nb)]
    free=[]
    for j in range(N):
        t={k: {1,2} for k in range(j-1)}
        if j: t[j-1]={0,1}
        free.append([click({j: {1}}), click(t)])
    free.append([click({X: {0}}), click({Y: {0}})])
    free.append([click({}), click({X: {0,2}, Y: {0,2}}), click({}), click({N-1: {0,1}})])
    return Board(2, free, [ring]*(N+1)+[True]), ((0,)*(N+2), (0,)*N+(2,2), 1)
if __name__=='__main__':
    for N in range(1, int(sys.argv[1])+1):
        for ring in (True, False):
            b, s=family(N, ring); assert b.fall(*s)==s[1]
            h=b.half()
            row=[]
            for lag in (False, True):
                w,pw=b.bfs(s, lag, lambda x: x[0][-1]==2); q,ph=h.bfs(s, lag, lambda x: x[0][-1]==4)
                fl=sum(a[2]!=c[2] for a,c in zip(pw,pw[1:]))
                row+= [w, fl, q]
            print(N, 'ring' if ring else 'stop', row, flush=True)

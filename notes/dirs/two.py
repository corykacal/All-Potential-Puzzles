# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import itertools, time, sys
from one import table, reach, X, Y, NEG
def relaxed(dirs, a, b, limit=10**9, stop=1):
    """every place of the window is outside the walls or held shut at 000 by one plate; more freedom never hurts"""
    W = [(x, y) for y in range(b) for x in range(a)]; n = len(W); at = {p: k for k, p in enumerate(W)}
    S, T = table(dirs, W); sets = list(itertools.product((0,1), repeat=3)); found = []; seen = 0
    # shifted[i][k] = place whose relative shift is k when plate i is out
    sh = [[at.get((p[0]+d[0], p[1]+d[1])) for p in W] for d in dirs]
    for f in itertools.product((1,2,3,0), repeat=n):
        seen += 1
        O = 0; B0 = [0,0,0]; B1 = [0,0,0]
        for k, v in enumerate(f):
            if v:
                O |= 1 << k; B0[v-1] |= 1 << k
                t = sh[v-1][k]
                if t is not None: B1[v-1] |= 1 << t
        F = [O & ~(B1[0] if s[0] else B0[0]) & ~(B1[1] if s[1] else B0[1]) & ~(B1[2] if s[2] else B0[2]) for s in sets]
        if not all(F[1:]): continue
        alive = sum(x << n*k for k, x in enumerate(F))
        good = set()
        for v in range(n, 8*n):
            if not alive >> v & 1: continue
            best = {}
            for w, c in reach(S, T, alive, v).items(): best[S[w][0]] = min(c, best.get(S[w][0], 9))
            if len(best) == 7 and all(c == sum(x != y for x, y in zip(s, S[v][0])) for s, c in best.items()): good.add(S[v][0])
        done = len(good) == 7
        if done:
            found.append(f)
            if len(found) >= stop: break
    return seen, found
if __name__ == "__main__":
    for dirs, name in [((X,X,Y), "xxy"), ((X,X,X), "xxx"), ((X,X,NEG(X)), "xx-x")]:
        for a, b in [(2,2),(3,2),(2,3),(3,3)]:
            t0 = time.time(); r = relaxed(dirs, a, b); print(name, a, b, r, round(time.time()-t0, 1)); sys.stdout.flush()

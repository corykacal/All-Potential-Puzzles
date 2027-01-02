# Hourglass: does it help to leave a wheel between two clicks?
# Same board and sizes as hourglass_check.py. Each wheel has 18 stops, nine clicks and nine places between them.
# Between two clicks a tooth fits only if the rim is open at both, so a half-turned wheel can hold bars that no single click holds.
# Two ways to cheat: lay the toy on its side, where nothing falls, and spin a wheel past a stop before some bars or the marble drop.
import collections, itertools, time
RIMS = ['u-uuuuuu-', 'u-uu-uu--', 'uu-uuuu-u']; BARS = ['T.T.T....TT', 'TT....TT..T', '.T.TTT....T']; HOLES = [2, 2, 7]
Q, H = 9, 26                     # clicks a turn, bar travel in half millimetres

def search(half, side, spin):
    R = 2 if half else 1; N = Q*R
    teeth = [[6.5*(c-2) for c, x in enumerate(b) if x == 'T'] for b in BARS]
    def open_at(i, j, t):
        q, r = divmod(t, R)
        return all(RIMS[i][(3*j-q-e) % Q] == 'u' for e in range(r+1))
    free = [[[open_at(i, j, t) for t in range(N)] for j in range(3)] for i in range(3)]
    level = [[[any(abs(t+o/2-26*i) < 5.5-1e-9 for t in teeth[j]) for o in range(H+1)] for j in range(3)] for i in range(3)]
    def fall(th, bars, way):     # way: 1 upright, -1 upside down, 0 on its side
        out = []
        for j, o in enumerate(bars):
            while way and 0 <= o+way <= H and all(not level[i][j][o+way] or free[i][j][th[i]] for i in range(3)): o += way
            out.append(o)
        return tuple(out)
    def drop(th, k, way):
        while way == 1 and k < 3 and th[k] == HOLES[k]*R: k += 1
        while way == -1 and k > 0 and th[k-1] == HOLES[k-1]*R: k -= 1
        return k
    def moves(s):
        th, bars, k, way = s
        for w in ((1, -1, 0) if side else (1, -1)):
            if w != way: yield th, fall(th, bars, w), drop(th, k, w), w
        for i in range(3):
            for d in (1, -1):
                now, t = {(bars, k)}, th[i]
                for _ in range(N-1):
                    t = (t+d) % N; th2 = th[:i]+(t,)+th[i+1:]; later = set()
                    for b, m in now:
                        if any(level[i][j][b[j]] and not free[i][j][t] for j in range(3)): continue
                        b2, m2 = fall(th2, b, way), drop(th2, m, way)
                        yield th2, b2, m2, way
                        later |= set(itertools.product(itertools.product(*zip(b, b2)), (m, m2))) if spin else {(b2, m2)}
                    now = later
                    if not now: break
    th = (0, 0, 0); start = (th, fall(th, (0, 0, 0), 1), 0, 1)
    dist = {start: 0}; todo = [start]; back = collections.defaultdict(list); best = None
    for s in todo:
        if s[2] == 3 and best is None: best = dist[s]
        for t in set(moves(s)):
            back[t].append(s)
            if t not in dist: dist[t] = dist[s]+1; todo.append(t)
    won = {s for s in dist if s[2] == 3}; todo = list(won)
    for s in todo:
        for p in back[s]:
            if p not in won: won.add(p); todo.append(p)
    return best, len(dist), len(dist)-len(won)

for half, side, spin in itertools.product((False, True), repeat=3):
    t = time.time(); best, count, lost = search(half, side, spin)
    name = ', '.join(n for n, on in (('half stops', half), ('on its side', side), ('fast spin', spin)) if on) or 'plain play'
    print(name, '|', best, 'moves |', count, 'positions |', lost, 'cannot win |', round(time.time()-t, 1), 's', flush=True)

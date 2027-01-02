#!/usr/bin/env python3
"""Independent check of Gemfall layouts. Shares no code with lantern_c.js and trusts nothing in the file but the hardware.

  python3 check.py layouts/*.json          every claim of every layout (about 5 s each)
  python3 check.py --fine 40               random small boards (2 wheels, 2 bars) on a 1/8-station grid with real distances

Every number comes from a complete search of the connected settings. Model: a wheel turned by w shows rim site p-w at place p,
bar j stands at place sites[j]; a tooth at the bar's height may not meet a solid site. One hand move = one part, one direction,
any distance, with the marble dropping in passing.
OFF-STATION TEST (exact, not sampled): parts touch within 3/4 station, so each wheel coordinate falls into 6 slabs (within 1/4 of a
station, one site active) and 6 bands (two sites active), each bar into 3 slabs and 2 bands. Free space is a union of those
12^4 x 5^3 cells, and every motion, also of several parts at once, can be followed through cells that differ in one part. The marble
is allowed to drop anywhere in a cell where the two pockets can come within any tolerance under half a station, so the hand
count found here is a lower bound for play that stops between stations."""
import sys, json, itertools, numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components, dijkstra

W = np.indices((6, 6, 6, 6, 3, 3, 3)).reshape(7, -1)  # row p = position of part p in every setting
RAD = np.array([5832, 972, 162, 27, 9, 3, 1]); START = 0
assert (RAD @ W == np.arange(W.shape[1])).all()

def legal_mask(L):
    ok = np.ones(W.shape[1], bool)
    for i in range(4):
        rim = np.array([L["solid"][i] >> q & 1 for q in range(6)], bool)
        for j in range(3):
            tooth = np.array([L["teeth"][i][j] >> h & 1 for h in range(3)], bool)
            ok &= ~(rim[(L["sites"][j] - W[i]) % 6] & tooth[W[4 + j]])
    return ok

def component(ok):  # settings joined to the start by one-station steps of single parts
    a, b = [], []; ids = np.arange(len(ok))
    for p in range(7):
        n = 6 if p < 4 else 3; go = ok & ((W[p] + 1 < n) | (p < 4)); s = ids[go]; t = s + ((W[p][s] + 1) % n - W[p][s]) * RAD[p]; k = ok[t]; a.append(s[k]); b.append(t[k])
    a, b = np.concatenate(a), np.concatenate(b); _, lab = connected_components(csr_matrix((np.ones(len(a), bool), (a, b)), shape=(len(ok),) * 2), directed=False)
    return np.flatnonzero((lab == lab[START]) & ok)

def aligned(L, S):  # al[f][k]: in setting S[k] the marble on floor f has a hole under it
    a = [(L["pocket"][i] + W[i][S]) % 6 for i in range(4)] + [np.full(len(S), L["exit"])]
    return np.array([a[f] == a[f + 1] for f in range(4)])

def settle(al, f, k):  # let the marble fall as far as it can
    f = f.copy()
    for _ in range(4):
        m = f < 4; m[m] = al[f[m], k[m]]; f[m] += 1
    return f

def edges(S, al, hand):  # every move from every (floor, setting); node = floor*n + setting, exit = 4n
    n = len(S); where = np.full(W.shape[1], -1); where[S] = np.arange(n); out = []
    for f0 in range(4):
        for p in range(7):
            m = 6 if p < 4 else 3
            for d in (1, -1):
                src = np.arange(n); k = src.copy(); f = np.full(n, f0)
                for dist in range(1, (12 if p < 4 else 3) if hand else 2):
                    x = W[p][S[k]]; y = x + d; go = np.ones(len(k), bool) if p < 4 else (y >= 0) & (y < m); k, f, src, x, y = k[go], f[go], src[go], x[go], y[go]
                    t = where[S[k] + (y % m - x) * RAD[p]]; go = t >= 0; k, f, src = t[go], f[go], src[go]; f = settle(al, f, k)
                    out.append(np.stack([f0 * n + src, np.where(f < 4, f * n + k, 4 * n), np.full(len(k), dist), np.full(len(k), p)])); go = f < 4; k, f, src = k[go], f[go], src[go]
    return np.concatenate(out, axis=1)

def graph(E, n): return csr_matrix((np.ones(E.shape[1]), (E[0], E[1])), shape=(4 * n + 1,) * 2)
def depth(G, src): return dijkstra(G, indices=src, unweighted=True)

def hands(L, hand=True):
    ok = legal_mask(L)
    if not ok[START]: return None
    S = component(ok); al = aligned(L, S); E = edges(S, al, hand); return depth(graph(E, len(S)), 0)[4 * len(S)]

def without(L, what, i, j=None, b=None):
    A = {**L, "solid": list(L["solid"]), "teeth": [list(t) for t in L["teeth"]]}
    if what == "bar":
        for t in A["teeth"]: t[i] = 0
    elif what == "rim": A["solid"][i] = 0
    elif what == "block": A["solid"][i] &= ~(1 << j)
    elif what == "tooth": A["teeth"][i][j] &= ~(1 << b)
    elif what == "crossing": A["teeth"][i][j] = 0
    return A

def floor_range(E, n, H, fw, bw):  # least and most moves on each floor over ALL shortest solutions
    u, v = E[0], E[1]; keep = fw[u] + 1 + bw[v] == H; nxt = {}
    for a, b in set(zip(u[keep].tolist(), v[keep].tolist())): nxt.setdefault(a, []).append(b)
    came = {0: {0}}; lo, hi = [99] * 4, [0] * 4; layer = [0]
    for t in range(int(H)):
        new = {}
        for a in layer:
            f = a // n
            for b in nxt.get(a, []):
                g = 4 if b == 4 * n else b // n
                if g == f: new.setdefault(b, set()).update(came[a]); continue
                for s in came[a]: lo[f] = min(lo[f], t + 1 - s); hi[f] = max(hi[f], t + 1 - s)
                for h in range(f + 1, g if g < 4 else 4): lo[h] = 0
                if g < 4: new.setdefault(b, set()).add(t + 1)
        came = new; layer = list(new)
    return lo, hi

# ---------- positions between stations
CW = np.arange(12); CB = np.arange(5)  # even = slab around station c/2, odd = band between (c-1)/2 and (c+1)/2
ACT = lambda c: [c // 2] if c % 2 == 0 else [c // 2, c // 2 + 1]
def off_station(L):
    shape = (12,) * 4 + (5,) * 3; rad = np.array([int(np.prod(shape[k + 1:])) for k in range(7)]); ok = np.ones(shape, bool)
    for i in range(4):
        for j in range(3):  # rim site q is active at place p when p-w is within 3/4 of q; w in cell c -> sites p-ACT(c)
            bad = np.array([[any(L["solid"][i] >> ((L["sites"][j] - a) % 6) & 1 for a in ACT(c)) and any(L["teeth"][i][j] >> h & 1 for h in ACT(b)) for b in CB] for c in CW])
            sh = [1] * 7; sh[i], sh[4 + j] = 12, 5; ok &= ~bad.reshape(sh)
    flat = ok.ravel(); todo = [0]; seen = np.zeros(flat.size, bool); seen[0] = True; cells = [0]
    while todo:  # flood fill through cells that differ in one part
        c = np.array(todo); nx = []
        for p in range(7):
            x = c // rad[p] % shape[p]
            for d in (1, -1):
                y = x + d; go = np.ones(len(c), bool) if p < 4 else (y >= 0) & (y < 5); t = c[go] + (y[go] % shape[p] - x[go]) * rad[p]; nx.append(t[flat[t]])
        t = np.unique(np.concatenate(nx)); t = t[~seen[t]]; seen[t] = True; todo = t.tolist(); cells += todo
    C = np.array(sorted(cells)); X = np.array([C // rad[p] % shape[p] for p in range(7)]); n = len(C); where = np.full(flat.size, -1); where[C] = np.arange(n)
    st = (X % 2 == 0).all(0); stations = set((RAD @ (X[:, st] // 2)).tolist())
    al = []
    for f in range(4):  # can the pockets meet inside this cell? positions in half stations; mixed slab and band reach both whole differences
        need = (L["pocket"][f + 1] - L["pocket"][f]) % 6 if f < 3 else (L["exit"] - L["pocket"][3]) % 6
        diff = X[f] - X[f + 1] if f < 3 else X[3]; al.append(np.where(diff % 2 == 0, (diff // 2 - need) % 6 == 0, (((diff - 1) // 2 - need) % 6 == 0) | (((diff + 1) // 2 - need) % 6 == 0)) if f < 3 else np.where(diff % 2 == 0, (diff // 2 - need) % 6 == 0, ((diff // 2 - need) % 6 == 0) | ((diff // 2 + 1 - need) % 6 == 0)))
    al = np.array(al); out = []
    for f0 in range(4):
        for p in range(7):
            for d in (1, -1):
                src = np.arange(n); k = src.copy(); f = np.full(n, f0)
                for _ in range(23 if p < 4 else 4):
                    x = X[p][k]; y = x + d; go = np.ones(len(k), bool) if p < 4 else (y >= 0) & (y < 5); k, f, src, x, y = k[go], f[go], src[go], x[go], y[go]
                    t = where[C[k] + (y % shape[p] - x) * rad[p]]; go = t >= 0; k, f, src = t[go], f[go], src[go]; f = settle(al, f, k)
                    out.append(np.stack([f0 * n + src, np.where(f < 4, f * n + k, 4 * n)])); go = f < 4; k, f, src = k[go], f[go], src[go]
                    if not len(k): break
    E = np.concatenate(out, axis=1); return stations, n, depth(graph(E, n), 0)[4 * n]

# ---------- one layout
def feel(path, ok):  # measured again from the printed solution
    at = lambda s: int(RAD @ np.array(s[:7])); used, last, share = set(), {}, [0] * 7; one = retr = shut = again = forced = run = 0; choice = []; prev = None
    for a, b in zip(path, path[1:]):
        p = [k for k in range(7) if a[k] != b[k]][0]; d = abs(a[p] - b[p]); one += d == 1 or (p < 4 and d == 5); e = frozenset((at(a), at(b))); retr += e in used; used.add(e); shut += last.get(p) == b[p]; last[p] = a[p]; share[p] += 1; again += prev is not None and prev[0] == p; n = 0
        for q in range(7):
            if prev and q == prev[0] and prev[1] == a[7]: continue
            for s in (1, -1):
                c = list(a[:7]); c[q] += s
                if q < 4: c[q] %= 6
                elif not 0 <= c[q] <= 2: continue
                if ok[at(c)]: n += 1; break
        choice.append(n); run = run + 1 if n < 2 else 0; forced = max(forced, run); prev = (p, a[7])
    return {"oneClickMoves": int(one), "retracedMoves": retr, "shuttleMoves": shut, "samePartAgain": again, "longestForced": forced, "movesPerPart": share, "choiceMean": round(sum(choice) / len(choice), 2)}

def replay(L, path, single, ok):
    pos = [0] * 7; fl = 0
    if list(path[0]) != [0] * 7 + [0]: return False
    for a, b in zip(path, path[1:]):
        ch = [k for k in range(7) if a[k] != b[k]]
        if len(ch) != 1: return False
        p, good = ch[0], False
        for d in (1, -1):
            c, f = list(a[:7]), a[7]
            for _ in range(1 if single else 11):
                c[p] += d
                if p < 4: c[p] %= 6
                elif not 0 <= c[p] <= 2: break
                if not ok[int(RAD @ np.array(c))]: break
                h = [(L["pocket"][i] + c[i]) % 6 for i in range(4)] + [L["exit"]]
                while f < 4 and h[f] == h[f + 1]: f += 1
                if c == list(b[:7]) and f == b[7]: good = True
                if f == 4: break
        if not good: return False
    return path[-1][7] == 4

def check(L):
    R = L.get("report", {}); bad = []; say = lambda c, t: None if c else bad.append(t); ok = legal_mask(L); S = component(ok); n = len(S); al = aligned(L, S); E = edges(S, al, True); G = graph(E, n); fw = depth(G, 0); bw = depth(G.T.tocsr(), 4 * n); H = fw[4 * n]; C = depth(graph(edges(S, al, False), n), 0)[4 * n]
    if not ok[START] or np.isinf(H): return ["start blocked" if not ok[START] else "no solution"], {}
    say(H == L["hands"], f"hands {H} not {L['hands']}"); say(C == L["clicks"], f"clicks {C} not {L['clicks']}"); say(len(L["handPath"]) - 1 == H and replay(L, L["handPath"], False, ok), "hand path"); say(len(L["clickPath"]) - 1 == C and replay(L, L["clickPath"], True, ok), "click path")
    lo, hi = floor_range(E, n, H, fw, bw); say(lo == R.get("floorHandsMin", lo) and hi == R.get("floorHandsMax", hi), f"floors {lo} {hi}"); say(max(hi) <= .4 * H, f"floor over 40%: {hi} of {H}"); say(min(lo) >= 2, f"floor under 2 moves {lo}")
    stuck = int(np.isinf(bw[:4 * n]).sum()); far = int(bw[:4 * n].max()) if not stuck else -1; say(stuck == 0, f"{stuck} dead states"); say(far == R.get("farthestFromExit", far), "farthest")
    w = E[:, E[3] >= 0]; same = w[:, (w[0] < n) & (w[1] < 4 * n)]; A = csr_matrix((np.ones(same.shape[1]), (same[0] % n, same[1] % n)), shape=(n, n)); apart = []  # distances between places where two consecutive drops happen, marble ignored
    for f in range(3):
        a, b = np.flatnonzero(al[f]), np.flatnonzero(al[f + 1]); apart.append(int(dijkstra(A, indices=a, unweighted=True, min_only=True)[b].min()) if len(a) and len(b) else 99)
    say(min(apart) == R.get("dropsApartAtLeast", min(apart)), f"apart {apart}")
    idle = 0; single = []
    for i in range(4):
        single += [("block", i, q) for q in range(6) if L["solid"][i] >> q & 1] + [("tooth", i, j, h) for j in range(3) for h in range(3) if L["teeth"][i][j] >> h & 1]
    for x in single: idle += not hands(without(L, *x)) < H
    say(idle == 0, f"{idle} idle teeth or blocks")
    for k in range(7):
        q = without(L, "bar", k) if k < 3 else without(L, "rim", k - 3); v = [int(hands(q, False)), int(hands(q))]; say(v[1] < H, "part without effect"); say(v == R.get("removal", {}).get(("bar%d" % k) if k < 3 else "rim%d" % (k - 3), v), "removal numbers")
    for i in range(4):
        for j in range(3):
            if L["teeth"][i][j]: q = without(L, "crossing", i, j); say([int(hands(q, False)), int(hands(q))] == (R["crossing"][i][j] if R else 0), "crossing numbers")
    say(all(t != 7 for r in L["teeth"] for t in r) and all(0 < bin(g).count("1") < 6 for g in L["solid"]), "tooth set or rim"); F = feel(L["handPath"], ok)
    for k, v in F.items(): say(k not in R or R[k] == v or (k == "choiceMean" and abs(R[k] - v) < .011), f"{k} {v} not {R.get(k)}")
    st, cells, low = off_station(L); say(st == set(S.tolist()), "off-station play reaches other settings"); say(low == H, f"off-station bound {low} under {H}")
    return bad, dict(hands=int(H), clicks=int(C), floors=[a if a == b else f"{a}-{b}" for a, b in zip(lo, hi)], settings=n, farthest=far, apart=min(apart), features=len(single), cells=cells, offStationHands=int(low), retraced=F["retracedMoves"], forced=F["longestForced"], choice=F["choiceMean"])

# ---------- small boards on a fine grid: 2 wheels, 2 bars, 1/8 station, contact judged by real distance
def fine(count):
    rnd = np.random.default_rng(7); g = 8; wrong = solved = 0
    for _ in range(count):
        while True:
            sol = rnd.integers(1, 63, 2); tee = rnd.choice([0, 1, 2, 4, 3, 5, 6], (2, 2)); site = [0, 2]; ok = np.ones((48, 48, 17, 17), bool); x = np.arange(48) / g; h = np.arange(17) / g
            for i in range(2):
                for j in range(2):
                    near = np.zeros(48, bool)
                    for q in range(6):
                        if sol[i] >> q & 1: d = np.abs((site[j] - x - q + 3) % 6 - 3); near |= d < .75
                    hit = np.zeros(17, bool)
                    for b in range(3):
                        if tee[i][j] >> b & 1: hit |= np.abs(h - b) < .75
                    sh = [1] * 4; sh[i], sh[2 + j] = 48, 17; ok &= ~(near[:, None] & hit[None]).reshape(sh)
            if ok[0, 0, 0, 0]: break
        seen = np.zeros_like(ok); seen[0, 0, 0, 0] = True  # all parts may move at once: every one of the 80 neighbours of a grid point is a step
        while True:
            new = seen.copy()
            for ax in range(4):
                a = new.copy()
                for d in (1, -1):
                    r = np.roll(a, d, ax)
                    if ax > 1: r[(slice(None),) * ax + ((0 if d == 1 else -1),)] = False
                    new |= r
            new &= ok
            if (new == seen).all(): break
            seen = new
        st = {(0, 0, 0, 0)}; todo = [(0, 0, 0, 0)]
        while todo:
            s = todo.pop()
            for p in range(4):
                for d in (1, -1):
                    t = list(s); t[p] += d
                    if p < 2: t[p] %= 6
                    elif not 0 <= t[p] <= 2: continue
                    t = tuple(t)
                    if t not in st and ok[tuple(v * g for v in t)]: st.add(t); todo.append(t)
        got = set(map(tuple, np.argwhere(seen[::g, ::g, ::g, ::g]).tolist())); wrong += got != st; solved += 1
    print(f"fine grid: {solved} random small boards, all parts moving at once in 1/8-station steps, {wrong} reach a setting that station play does not")
    return wrong

if __name__ == "__main__":
    a = sys.argv[1:]
    if a and a[0] == "--fine": sys.exit(fine(int(a[1])) > 0)
    fails = 0
    for p in a:
        bad, info = check(json.load(open(p))); fails += bool(bad); print(("FAIL " if bad else "pass ") + p.split("/")[-1], " ".join(f"{k}={v}" for k, v in info.items()).replace(", ", ",").replace("'", ""), *bad, sep="  ", flush=True)
    print(len(a), "layouts,", fails, "failed"); sys.exit(fails > 0)

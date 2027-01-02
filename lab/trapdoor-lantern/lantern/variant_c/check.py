#!/usr/bin/env python3
"""Independent re-check of Lantern C layouts. Shares no code or tables with the JS: legality comes from arc and height
intervals in degrees and millimetres, search is a plain dictionary BFS. usage: check.py layout.json [--continuous]"""
import json, sys
from collections import deque
from fractions import Fraction as F
STEP, HALF_SOLID, HALF_TOOTH, TALL = 6, 37, 8, F(9, 2)   # contact half width 45 deg = 3/4 station; 4.5 mm = 3/4 step
def load(p):
    L = json.load(open(p)); return L
def collide(L, i, j, w, b):
    for s in range(6):
        if not L["solid"][i] >> s & 1: continue
        d = (60 * (s + w) - 60 * L["sites"][j]) % 360; d = min(d, 360 - d)
        if d >= HALF_SOLID + HALF_TOOTH: continue
        for h in range(3):
            if L["teeth"][i][j] >> h & 1 and abs(STEP * b - STEP * h) < TALL: return True
    return False
def legal(L, x): return not any(collide(L, i, j, x[i], x[4 + j]) for i in range(4) for j in range(3))
def table(L):
    return {(i, j, w, b): collide(L, i, j, w, b) for i in range(4) for j in range(3) for w in range(6) for b in range(3)}
def ang(L, i, x): return (L["pocket"][i] + x[i]) % 6
def can_drop(L, f, x): return ang(L, f, x) == (ang(L, f + 1, x) if f < 3 else L["exit"])
def settle(L, f, x):
    while f < 4 and can_drop(L, f, x): f += 1
    return f
def moves(T, x, hand):
    for p in range(7):
        for d in (-1, 1):
            y = list(x); seq = []
            for _ in range(24 if hand and p < 4 else 2 if hand else 1):
                y[p] += d
                if p < 4: y[p] %= 6
                elif not 0 <= y[p] <= 2: break
                if p < 4: bad = any(T[p, j, y[p], y[4 + j]] for j in range(3))
                else: bad = any(T[i, p - 4, y[i], y[p]] for i in range(4))
                if bad: break
                seq.append(tuple(y))
            yield seq
def search(L, hand=False, tilt=False, T=None, start=(0,) * 7):
    """tilt: the player may hold or return the gem freely whenever pockets line up (any orientation)."""
    T = T or table(L)
    def close(f, x):
        if not tilt: return [settle(L, f, x)]
        S, q = {f}, [f]
        while q:
            g = q.pop()
            for h in ([g + 1] if g < 4 and can_drop(L, g, x) else []) + ([g - 1] if 0 < g < 4 and can_drop(L, g - 1, x) else []):
                if h not in S: S.add(h); q.append(h)
        return sorted(S)
    seen = {(start, f): 0 for f in close(0, start)}; q = deque(seen)
    while q:
        s = q.popleft(); x, f = s
        for seq in moves(T, x, hand):
            fs = {f}
            for y in seq:
                fs = {h for g in fs for h in close(g, y)}
                if 4 in fs: return seen[s] + 1, len(seen)
                for g in fs:
                    if (y, g) not in seen: seen[y, g] = seen[s] + 1; q.append((y, g))
    return None, len(seen)
def replay(L, path, hand):
    T = table(L); f = 0; x = (0,) * 7; assert legal(L, x)
    for s in path[1:]:
        y = tuple(s[:7]); ok = False
        for seq in moves(T, x, hand):
            g = f
            for z in seq:
                g = settle(L, g, z)
                if z == y and g == s[7]: ok = True; break
            if ok: break
        assert ok, (x, y); x, f = y, s[7]
    return f == 4
def component(L):
    T = table(L); seen = {(0,) * 7}; q = [(0,) * 7]
    while q:
        for seq in moves(T, q.pop(), False):
            for y in seq:
                if y not in seen: seen.add(y); q.append(y)
    return seen
def continuous(L, comp):
    """Critical-level grid (i, i+1/4, i+3/4 on every axis, exact for |d|<3/4). Every reachable off-station pose must round to
    reachable stations only. Two pockets that line up off-station have equal fractions, so they round to a station line-up too."""
    def fits(x):
        for i in range(4):
            for j in range(3):
                for w in near(x[i], True):
                    for b in near(x[4 + j], False):
                        if T[i, j, w, b]: return False
        return True
    def near(q, cyc):  # q in quarter units; stations with |x-i|<3/4
        k, r = divmod(q, 4)  # at i+1/4 station i+1 is exactly 3/4 away: touching, allowed
        o = [k] if r < 2 else [k + 1]
        return [v % 6 for v in o] if cyc else o
    def mid(q, r, cyc):  # open interval between neighbouring levels q<r
        k = q // 4; o = [k, k + 1] if q % 4 == 1 else [k] if q % 4 == 0 else [k + 1]
        return [v % 6 for v in o] if cyc else o
    T = table(L); up = {0: 1, 1: 2, 3: 1}; dn = {0: 1, 1: 1, 3: 2}; s0 = (0,) * 7; seen = {s0}; q = [s0]; line = 0
    while q:
        x = q.pop()
        for p in range(7):
            for d in (1, -1):
                y = x[p] + (up[x[p] % 4] if d > 0 else -dn[x[p] % 4])
                if p >= 4 and not 0 <= y <= 8: continue
                lo, hi = (x[p], y) if d > 0 else (y, x[p]); act = mid(lo, hi, p < 4)
                if p < 4: bad = any(T[p, j, w, b] for w in act for j in range(3) for b in near(x[4 + j], False))
                else: bad = any(T[i, p - 4, w, b] for b in act for i in range(4) for w in near(x[i], True))
                if bad: continue
                z = list(x); z[p] = y % 24 if p < 4 else y; z = tuple(z)
                if z not in seen: seen.add(z); q.append(z)
                if len(seen) > 3_000_000: return "stopped at 3M poses"
    for x in seen:
        r = tuple((near(v, k < 4)[0]) for k, v in enumerate(x)); assert r in comp, (x, r)
    return f"{len(seen)} critical poses reachable, all retract to the {len(comp)} station states"
if __name__ == "__main__":
    for p in [a for a in sys.argv[1:] if not a.startswith("--")]:
        L = load(p); T = table(L); c, n = search(L, T=T); h, _ = search(L, True, T=T); ct, _ = search(L, tilt=True, T=T); ht, _ = search(L, True, True, T)
        comp = component(L); R = L["report"]; assert (c, h) == (L["clicks"], L["hands"]), (c, h); assert replay(L, L["clickPath"], False) and replay(L, L["handPath"], True); assert len(comp) == R["component"]
        for j in range(3): A = json.loads(json.dumps(L)); [t.__setitem__(j, 0) for t in A["teeth"]]; assert [search(A)[0], search(A, True)[0]] == R["removal"][f"bar{j}"]
        for i in range(4): A = json.loads(json.dumps(L)); A["solid"][i] = 0; assert [search(A)[0], search(A, True)[0]] == R["removal"][f"rim{i}"]
        idle = 0
        for i in range(4):
            for k in [("s", s) for s in range(6) if L["solid"][i] >> s & 1] + [("t", j, b) for j in range(3) for b in range(3) if L["teeth"][i][j] >> b & 1]:
                A = json.loads(json.dumps(L))
                if k[0] == "s": A["solid"][i] ^= 1 << k[1]
                else: A["teeth"][i][k[1]] ^= 1 << k[2]
                idle += (search(A)[0], search(A, True)[0]) == (c, h)
        assert idle == R["idleFeatures"]
        # lowest hand count from every loading pose at the top
        lows = [search(L, True, T=T, start=x)[0] for x in comp if ang(L, 0, x) == L["top"]] if len(comp) < 1500 else None
        if lows: assert min(lows) == R["loadHands"][0] and max(lows) == R["loadHands"][2]
        print(p.split("/")[-1], f"OK clicks {c} hands {h} | with free tilting {ct}/{ht} | removals, idle={idle}, paths, component {len(comp)} agree | loads", (min(lows), max(lows), len(lows)) if lows else "skipped", "|", continuous(L, comp) if "--continuous" in sys.argv else "", flush=True)

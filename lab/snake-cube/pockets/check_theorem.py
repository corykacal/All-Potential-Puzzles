"""Brute-force check of THEOREM.md. Shares no code with pockets.js or Pockets.lean.

Run:  python3 -B check_theorem.py            under a minute, standard library only
      python3 -B check_theorem.py --deep     adds all regions without a 2x2 block to 18 cells (needs g++)

A stance is the tuple of shape ids (up, down, north, south, east, west).
A region is a connected set of bare cells. A board is a set of floor cells, a start
cell, and pegs {cell: shape}. Posts are simply cells missing from the floor.
"""
import collections, itertools, os, random, subprocess, sys, tempfile, time

HOME = (1, 0, 2, 3, 4, 5)                       # star down, as in the contract
STEP = {"E": (1, 0), "W": (-1, 0), "N": (0, 1), "S": (0, -1)}
DIRS = "EWNS"
T0 = time.time()


def roll(c, d):
    u, dn, n, s, e, w = c
    return {"E": (w, e, n, s, u, dn), "W": (e, w, n, s, dn, u),
            "N": (s, n, u, dn, e, w), "S": (n, s, dn, u, e, w)}[d]


STANCES, ODD = [HOME], {HOME: 0}
for c in STANCES:
    for d in DIRS:
        if roll(c, d) not in ODD:
            ODD[roll(c, d)] = 1 - ODD[c]
            STANCES.append(roll(c, d))
NUM = {c: i for i, c in enumerate(STANCES)}
TURN = [[NUM[roll(c, d)] for d in DIRS] for c in STANCES]
DOWN = [c[1] for c in STANCES]


def go(p, k):
    dx, dy = STEP[DIRS[k]]
    return p[0] + dx, p[1] + dy


def say(ok, text):
    print(("ok    " if ok else "FAIL  ") + f"{text}   [{time.time() - T0:.0f} s]", flush=True)
    if not ok:
        sys.exit(1)


# ---- regions ---------------------------------------------------------------

def reach(Q, p, c=0):
    """Rolls needed from stance c on cell p to every (cell, stance) without leaving Q."""
    dist, now = {(p, c): 0}, [(p, c)]
    while now:
        new = []
        for p, c in now:
            n = dist[p, c] + 1
            for k in range(4):
                q = go(p, k)
                if q in Q and (q, TURN[c][k]) not in dist:
                    dist[q, TURN[c][k]] = n
                    new.append((q, TURN[c][k]))
        now = new
    return dist


def blocks(Q):
    return [(x, y) for x, y in Q if (x + 1, y) in Q and (x, y + 1) in Q and (x + 1, y + 1) in Q]


def has_2x3(Q):
    B = set(blocks(Q))
    return any((x + 1, y) in B or (x, y + 1) in B for x, y in B)


def shared_cells(Q):
    """Cells that lie in two different 2x2 blocks. A room is a region with such a cell."""
    seen = collections.Counter((x + i, y + j) for x, y in blocks(Q) for i in (0, 1) for j in (0, 1))
    return [c for c, v in seen.items() if v > 1]


def shared_block_cell(Q):
    return bool(shared_cells(Q))


def holes(Q):
    """Does the region enclose any cell? Outside cells also touch at corners."""
    xs, ys = [p[0] for p in Q], [p[1] for p in Q]
    box = {(x, y) for x in range(min(xs) - 1, max(xs) + 2) for y in range(min(ys) - 1, max(ys) + 2)} - set(Q)
    todo = [(min(xs) - 1, min(ys) - 1)]
    left = box - set(todo)
    while todo:
        x, y = todo.pop()
        for q in [(x + i, y + j) for i in (-1, 0, 1) for j in (-1, 0, 1)]:
            if q in left:
                left.remove(q)
                todo.append(q)
    return bool(left)


# The pinned-corner rule. Color the four bottom corners of the cube at the start with
# 0..3. A roll keeps the two corners on the edge it tips over. The other two swap sides.
# Corners are keyed (east?, north?).
def carry(col, k):
    dx, dy = STEP[DIRS[k]]
    out = {}
    for (e, n) in col:
        if dx:
            near = (e == (dx < 0))               # corner of the new cell on the shared edge
            out[e, n] = col[not e, n] if near else col[not e, not n]
        else:
            near = (n == (dy < 0))
            out[e, n] = col[e, not n] if near else col[not e, not n]
    return out


def pinned_colors(Q):
    p = min(Q)
    cols = {p: {(False, False): 0, (True, False): 1, (False, True): 2, (True, True): 3}}
    todo = [p]
    while todo:
        p = todo.pop()
        for k in range(4):
            q = go(p, k)
            if q in Q and q not in cols:
                cols[q] = carry(cols[p], k)
                todo.append(q)
    return {cols[b][True, True] for b in blocks(Q)}


def grow(level):
    out = set()
    for Q in level:
        for p in Q:
            for k in range(4):
                c = go(p, k)
                if c not in Q:
                    R = Q | {c}
                    mx, my = min(x for x, _ in R), min(y for _, y in R)
                    out.add(frozenset((x - mx, y - my) for x, y in R))
    return out


def picture(Q):
    xs, ys = [p[0] for p in Q], [p[1] for p in Q]
    return "\n".join("        " + "".join("o" if (x, y) in Q else "." for x in range(min(xs), max(xs) + 1))
                     for y in range(max(ys), min(ys) - 1, -1))


def check_group():
    say(len(STANCES) == 24 and sum(ODD.values()) == 12 and
        all(ODD[roll(c, d)] != ODD[c] for c in STANCES for d in DIRS),
        "24 stances, 12 even and 12 odd, every roll changes the parity")
    loops = [(0, 2, 1, 3), (1, 2, 0, 3), (1, 3, 0, 2), (0, 3, 1, 2)]

    def act(c, w):
        for k in w:
            c = TURN[c][k]
        return c
    orders = all(act(c, w) != c and act(c, w * 3) == c for c in range(24) for w in loops)
    sizes = set()
    for a, b in itertools.combinations(loops, 2):
        seen, todo = {0}, [0]
        while todo:
            c = todo.pop()
            for w in (a, b):
                if act(c, w) not in seen:
                    seen.add(act(c, w))
                    todo.append(act(c, w))
        sizes.add(len(seen))
    say(orders and sizes == {12}, "each 2x2 loop has order 3, any two of the four at a cell give all 12 stances")
    fits = all({DOWN[TURN[c][k]] for c in range(24) if ODD[STANCES[c]] == odd} == set(range(6))
               for k in range(4) for odd in (0, 1))
    say(fits, "twelve stances on a cell bring every pocket down on every neighbor")


def check_regions(top):
    """Every region up to `top` cells, turned and mirrored copies included."""
    level, first, total = {frozenset([(0, 0)])}, {}, 0
    worst, pick_worst, table = {}, {}, collections.defaultdict(set)
    for n in range(1, top + 1):
        if n > 1:
            level = grow(level)
        total += len(level)
        count = collections.Counter()
        for Q in level:
            dist = reach(Q, min(Q))
            per = collections.Counter(p for p, _ in dist)
            order = per[min(Q)]
            assert set(per.values()) == {order} and order in (1, 2, 3, 4, 12), (Q, per)
            count[order] += 1
            first.setdefault(order, []).append(Q) if order not in first or len(first[order][0]) == n else None
            side = collections.defaultdict(set)   # which pockets can come down, side by side
            for p, c in dist:
                for k in range(4):
                    if go(p, k) not in Q:
                        side[p, k].add(DOWN[TURN[c][k]])
            table[order] |= {len(v) for v in side.values()}
            if shared_block_cell(Q):
                assert order == 12, Q
            if not holes(Q):
                pins = pinned_colors(Q)
                assert order == (1 if not pins else 3 if len(pins) == 1 else 12), Q
            if has_2x3(Q) and n <= 9:
                for p in Q:
                    far = reach(Q, p)
                    worst[n] = max(worst.get(n, 0), max(far.values()))
                    best = {}
                    for (q, c), v in far.items():
                        for k in range(4):
                            if go(q, k) not in Q:
                                key = q, k, DOWN[TURN[c][k]]
                                best[key] = min(best.get(key, 99), v + 1)
                    pick_worst[n] = max(pick_worst.get(n, 0), max(best.values()))
        print("     ", n, "cells:", len(level), "regions, by order", dict(sorted(count.items())))
    say(True, f"{total} regions: order is 1, 2, 3, 4 or 12 and the same on every cell; "
              "two blocks sharing a cell give 12; the pinned-corner rule holds without holes")
    for order, Qs in sorted(first.items()):
        print(f"      smallest of order {order}: {len(Qs[0])} cells, {len(Qs)} placed shapes, one of them")
        print(picture(max(Qs, key=sorted)))
    say(table[1] == {1} and table[2] <= {1, 2} and table[3] == {3} and table[12] == {6},
        f"pockets that one side of a region can offer, by order: {dict(sorted(table.items()))}")
    say(all(worst[n] == 2 * n for n in worst),
        f"regions with a 2x3 block: farthest two stances are exactly 2M rolls apart {worst}")
    say(all(pick_worst[n] <= 2 * n for n in pick_worst),
        f"and the slowest pickup takes at most 2M rolls {pick_worst}")


def check_bound_proof():
    """The finite step behind the 2M bound, then long corridors to see that it is attained."""
    room = {(x, y) for x in range(3) for y in range(2)}
    far = {p: reach(room, p) for p in room}
    full = max(max(f.values()) for f in far.values())
    halves = []                                   # the three half-turns, as maps on stances
    for axis in ((1, 0, 3, 2, 4, 5), (1, 0, 2, 3, 5, 4), (0, 1, 3, 2, 5, 4)):
        halves.append([NUM[tuple(c[i] for i in axis)] for c in STANCES])
    pair = max(min(v, f[q, h[c]]) for f in far.values() for (q, c), v in f.items() for h in halves)
    say(full == 12 and pair <= 11, f"2x3 block: any stance to any other in {full} rolls, to one of two "
                                   f"that differ by a half-turn in {pair}")
    hit = {}
    for L in range(0, 13):
        Q = room | {(3 + i, 0) for i in range(L)}
        hit[len(Q)] = max(max(reach(Q, p).values()) for p in Q)
    say(all(v == 2 * m for m, v in hit.items()), f"block with a straight corridor attains 2M: {hit}")


def check_rings():
    bad = 0
    for w in range(3, 15):
        for h in range(3, 15):
            Q = {(x, y) for x in range(w) for y in range(h) if x in (0, w - 1) or y in (0, h - 1)}
            order = len([1 for p, _ in reach(Q, (0, 0)) if p == (0, 0)])
            a, b = (w - 1) % 4, (h - 1) % 4
            want = 1 if a == 0 or b == 0 or a == b == 2 else 3 if a % 2 and b % 2 else 2
            bad += order != want
    say(not bad, "one-cell-wide rings w x h up to 14 x 14: order 1, 2 or 3 by the rule in THEOREM.md, never 12")
    rule = True
    for L in range(0, 21):
        for other in (0, 1):
            Q = {(0, 0), (1, 0), (0, 1), (1, 1)} | {(2 + i, 0) for i in range(L + 2)}
            Q |= {(L + 2, -1), (L + 3, -1)} if other else {(L + 2, 1), (L + 3, 1)}
            order = len([1 for p, _ in reach(Q, (0, 0)) if p == (0, 0)])
            want = 3 if L % 4 == (0 if other else 2) else 12
            rule &= order == want
    say(rule, "two blocks joined by a straight corridor of L cells, L up to 20: order 3 or 12 by the rule")


# ---- boards ----------------------------------------------------------------

def steps(floor, start):
    """Steps from the start to every cell that is joined to it."""
    dist, order = {start: 0}, [start]
    for p in order:
        for k in range(4):
            if go(p, k) in floor and go(p, k) not in dist:
                dist[go(p, k)] = dist[p] + 1
                order.append(go(p, k))
    return dist


def joined(floor, start):
    return set(steps(floor, start))


def solve(floor, start, stance, pegs):
    """Exact search over (cell, stance, set of pegs left). Knows nothing of the theorem.
    Returns the rolls from the start to every position met, and the rolls from there to a win."""
    names = sorted(pegs)
    bit = {c: 1 << i for i, c in enumerate(names)}
    first = (start, stance, (1 << len(names)) - 1)
    dist, order, before = {first: 0}, [first], collections.defaultdict(list)
    for s in order:
        p, c, left = s
        for k in range(4):
            q = go(p, k)
            if q not in floor:
                continue
            e, rest = TURN[c][k], left
            if bit.get(q, 0) & left:
                if DOWN[e] != pegs[q]:
                    continue
                rest = left & ~bit[q]
            t = (q, e, rest)
            before[t].append(s)
            if t not in dist:
                dist[t] = dist[s] + 1
                order.append(t)
    win = {s: 0 for s in order if s[2] == 0}
    todo = collections.deque(win)
    while todo:
        t = todo.popleft()
        for s in before[t]:
            if s not in win:
                win[s] = win[t] + 1
                todo.append(s)
    return dist, win, first


def greedy(floor, start, stance, pegs):
    """Take any peg that can be had, never go back. Right because of (A)."""
    left = dict(pegs)
    while left:
        bare = {c for c in floor if c not in left}
        got = {go(p, k) for p, c in reach(bare, start, stance) for k in range(4)
               if left.get(go(p, k), -1) == DOWN[TURN[c][k]]}
        if not got:
            return False
        for c in got:
            del left[c]
    return True


def check_boards(count, seed=7):
    """Random boards of many outlines with one to six pegs, all start twists."""
    rng = random.Random(seed)
    tally, slow, positions = collections.Counter(), 0, 0
    for _ in range(count):
        w, h = rng.choice([(3, 3), (4, 3), (4, 4), (5, 3), (5, 4), (6, 2), (7, 2)])
        cells = [(x, y) for x in range(w) for y in range(h)]
        rng.shuffle(cells)
        n = rng.randint(1, 6)
        posts = rng.randint(0, max(0, min(6, len(cells) - n - 2)))
        floor = set(cells[posts:])
        start, pegcells = cells[posts], cells[posts + 1:posts + 1 + n]
        pegs = dict(zip(pegcells, rng.sample(range(6), n)))
        stance = rng.randrange(24)
        dist, win, first = solve(floor, start, stance, pegs)
        positions += len(dist)
        can = first in win
        if can:                                   # (A), with its count
            assert len(win) == len(dist)
            assert all(win[s] <= dist[s] + win[first] for s in dist)
        else:
            assert not win
        assert greedy(floor, start, stance, pegs) == can
        bare = joined(floor - set(pegs), start)
        whole = all(c in joined(floor, start) for c in pegs)
        if shared_block_cell(bare):               # (B)
            assert can == whole, (floor, start, pegs)
            tally["room, won" if can else "room, peg cut off"] += 1
            if can:                               # the bound proved in Lean
                b = max(shared_cells(bare))
                near, far = steps(floor - set(pegs), b), steps(floor, b)
                reachD = max([near[start]] + [far[c] for c in pegs])
                assert win[first] <= n * (2 * reachD + 12)
            if can and has_2x3(bare):             # j pegs left: at most N - j bare cells
                N = len(joined(floor, start))
                assert win[first] <= sum(2 * (N - j) for j in range(1, n + 1))
                slow = max(slow, win[first])
        else:
            tally["no room, won" if can else "no room, lost, peg cut off" if not whole else
                  "no room, lost, nothing cut off"] += 1
    say(True, f"{count} random boards, {positions} positions: never stuck, k + n rolls enough, greedy pickup "
              f"agrees with the exact solver, room theorem and both roll bounds hold; longest best solution "
              f"with a 2x3 block at the start {slow}")
    print("     ", dict(tally))


def check_one_sided(top):
    """Sharpness: with fewer than 12 stances some shape fails at every one-sided peg."""
    level, tried = {frozenset([(0, 0)])}, 0
    for n in range(1, top + 1):
        if n > 1:
            level = grow(level)
        for Q in level:
            start = min(Q)
            order = len([1 for p, _ in reach(Q, start) if p == start])
            outside = collections.Counter(go(p, k) for p in Q for k in range(4) if go(p, k) not in Q)
            for c, sides in outside.items():
                if sides == 1:
                    won = sum(1 for f in range(6) if solve(Q | {c}, start, 0, {c: f})[2] in
                              solve(Q | {c}, start, 0, {c: f})[1])
                    assert (won == 6) == (order == 12) and won <= (6 if order == 12 else 3)
                    tried += 1
    say(True, f"{tried} boards with one peg touched from one side (regions to {top} cells): all six shapes "
              "can be won exactly when the order is 12, otherwise at most three")


def offers(bare, start, pegcells):
    out = collections.defaultdict(set)
    for p, c in reach(bare, start):
        for k in range(4):
            if go(p, k) in pegcells:
                out[go(p, k)].add(DOWN[TURN[c][k]])
    return out


def kind(bare, start, pegcells):
    """Does the answer depend on which shape lies where? Star already in, all orders of the others."""
    P, memo = frozenset(pegcells), {}

    def off(got):
        if got not in memo:
            memo[got] = offers(bare | got, start, P - got)
        return memo[got]
    if not P <= joined(bare | P, start):
        return "peg cut off"
    won = lost = 0
    for shapes in itertools.permutations(range(1, 6), len(P)):
        want, got = dict(zip(sorted(P), shapes)), frozenset()
        while True:
            new = frozenset(c for c, fs in off(got).items() if want[c] in fs)
            if not new:
                break
            got |= new
        won, lost = won + (got == P), lost + (got != P)
    home = joined(bare, start)
    if shared_block_cell(home):
        assert not lost
        return "room at the start"
    if not lost:
        assert blocks(home), (bare, start, P)     # true on 3x3 boards and in the 4x4 samples
        return "no room, still every order"
    return "depends on the shapes" if won else "lost for every order"


def check_generator(samples, seed=3):
    cells, tally = [(x, y) for x in range(3) for y in range(3)], collections.Counter()
    for start in ((0, 0), (1, 0), (1, 1)):
        rest = [c for c in cells if c != start]
        for look in itertools.product("bare post peg".split(), repeat=8):
            P = [c for c, l in zip(rest, look) if l == "peg"]
            if 1 <= len(P) <= 5:
                tally[kind({start} | {c for c, l in zip(rest, look) if l == "bare"}, start, P)] += 1
    say(True, "every 3x3 layout with 1 to 5 pegs, every order of the shapes: a room always wins, and every "
              "layout that wins for all orders has a bare 2x2 block at the start")
    print("     ", dict(tally))
    rng = random.Random(seed)
    print("      random 4x4 layouts with five pegs, percent by number of posts")
    for posts in range(0, 7):
        t = collections.Counter()
        for _ in range(samples):
            cells = [(x, y) for x in range(4) for y in range(4)]
            rng.shuffle(cells)
            t[kind(frozenset(cells[6 + posts:] + cells[:1]), cells[0], cells[1:6])] += 1
        print("       ", posts, {k: round(100 * v / samples) for k, v in t.most_common()})
    say(True, f"{7 * samples} random 4x4 layouts sorted, same two facts hold")


DEEP = r"""
// Every region without a 2x2 block up to N cells (Redelmeier's method), sorted by order.
// A 2x2 block gives a third-turn, so orders 2 and 4 can only occur here.
#include <array>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <vector>
using namespace std;
typedef array<signed char, 6> P;
const int W = 64, OFF[4] = {1, -1, W, -W};
const P R[4] = {{5,4,2,3,0,1}, {4,5,2,3,1,0}, {3,2,0,1,4,5}, {2,3,1,0,4,5}}, ID = {0,1,2,3,4,5};
int N, edges; bool occ[W*W], seen[W*W]; vector<int> cells;
map<int, long long> count_[64]; map<int, vector<int>> sample;
P mul(const P& a, const P& b) { P r; for (int i = 0; i < 6; i++) r[i] = a[b[i]]; return r; }
P inv(const P& a) { P r; for (int i = 0; i < 6; i++) r[a[i]] = i; return r; }
int order() {
  static P T[W*W]; static int mark[W*W], stamp; stamp++;
  vector<int> s = {cells[0]}; T[cells[0]] = ID; mark[cells[0]] = stamp; set<P> gens, G = {ID};
  while (!s.empty()) { int p = s.back(); s.pop_back();
    for (int d = 0; d < 4; d++) { int q = p + OFF[d]; if (!occ[q]) continue; P t = mul(T[p], R[d]);
      if (mark[q] != stamp) { mark[q] = stamp; T[q] = t; s.push_back(q); }
      else if (t != T[q]) gens.insert(mul(t, inv(T[q]))); } }
  vector<P> S = {ID};
  while (!S.empty()) { P a = S.back(); S.pop_back(); for (auto& g : gens) { P b = mul(a, g); if (G.insert(b).second) S.push_back(b); } }
  return G.size();
}
bool block(int c) { for (int a : {1, -1}) for (int b : {W, -W}) if (occ[c+a] && occ[c+b] && occ[c+a+b]) return true; return false; }
void rec(vector<int>& todo, size_t from) {
  for (size_t i = from; i < todo.size(); i++) {
    int c = todo[i]; if (block(c)) continue;
    int e = 0; for (int d : OFF) e += occ[c+d];
    occ[c] = true; cells.push_back(c); edges += e; int n = cells.size(), o = edges < n ? 1 : order();
    count_[n][o]++; if (!sample.count(o) || sample[o].size() > cells.size()) sample[o] = cells;
    if (n < N) { size_t old = todo.size(); for (int d : OFF) if (!seen[c+d]) { seen[c+d] = true; todo.push_back(c+d); }
      vector<int> added(todo.begin() + old, todo.end()); rec(todo, i + 1); todo.resize(old); for (int q : added) seen[q] = false; }
    occ[c] = false; cells.pop_back(); edges -= e;
  }
}
int main(int, char** v) {
  N = atoi(v[1]); int o = (W/2)*W + W/2;
  for (int p = 0; p < W*W; p++) { int x = p % W, y = p / W; seen[p] = x < 2 || x > W-3 || y > W-3 || p <= o; }
  vector<int> todo = {o}; rec(todo, 0);
  for (auto& k : sample) { int n = k.second.size(); printf("%d %d %lld", k.first, n, count_[n][k.first]); for (int p : k.second) printf(" %d %d", p % W, p / W); puts(""); }
}
"""


def check_deep(top):
    """All regions without a 2x2 block up to `top` cells, in C++ for speed."""
    with tempfile.TemporaryDirectory() as d:
        src, exe = os.path.join(d, "deep.cpp"), os.path.join(d, "deep")
        with open(src, "w") as f:
            f.write(DEEP)
        subprocess.run(["g++", "-O2", "-o", exe, src], check=True)
        text = subprocess.run([exe, str(top)], check=True, capture_output=True, text=True).stdout
    small = {}
    for line in text.splitlines():
        order, n, placed, *xy = map(int, line.split())
        Q = set(zip(xy[::2], xy[1::2]))
        p = min(Q)
        assert len(Q) == n and not blocks(Q) and len([1 for q, _ in reach(Q, p) if q == p]) == order
        side = collections.defaultdict(set)
        for q, c in reach(Q, p):
            for k in range(4):
                if go(q, k) not in Q:
                    side[q, k].add(DOWN[TURN[c][k]])
        assert {len(v) for v in side.values()} <= {1: {1}, 2: {1, 2}, 3: {3}, 4: {2}, 12: {6}}[order]
        small[order] = n
        print(f"      no 2x2 block, order {order}: smallest {n} cells, {placed} placed shapes, one of them")
        print(picture(Q))
    say(small.get(2) == 10 and small.get(4) == 17, f"smallest regions without a 2x2 block, by order {small}")


if __name__ == "__main__":
    check_group()
    check_bound_proof()
    check_rings()
    check_regions(10)
    check_one_sided(7)
    check_boards(4000)
    check_generator(300)
    if "--deep" in sys.argv:
        check_deep(18)
    print(f"All checks passed in {time.time() - T0:.0f} s")

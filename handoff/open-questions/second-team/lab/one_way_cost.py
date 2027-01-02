"""Small checks for the note one_way_cost.md.

A one-way puzzle is a directed graph on positions 0..N-1 with start 0.
A solids-only machine is an undirected graph on configurations with a map to positions.
This program builds the machines of the note for random small puzzles and checks:

* history machine (configurations are plays of at most T moves): same positions reached within T
  moves, same shortest lengths, and cancellation of every random play leaves only moves made;
* plain layered copy (position, time) with undirected moves: how often it reaches wrong positions
  or gives too short lengths;
* pruned layered copy (keep (q, t) only if q is reached in exactly t moves): exact;
* saturated layered copy (layers 0..L-1 and one top layer, L = largest distance): exact reachable
  set and shortest lengths for plays of any length, and every move of the puzzle can be made from
  every configuration over its start (so every play of any length can be played);
* ratchet with three stops: the directed machine on (position, stop) has the same walks and the
  same traps as the puzzle;
* the family used for the lower bound on hidden copies.

Run: python3 one_way_cost.py  (a few seconds)
"""

import random
from collections import deque


def directed_dist(n, adj, s=0):
    d = {s: 0}
    dq = deque([s])
    while dq:
        p = dq.popleft()
        for q in adj[p]:
            if q not in d:
                d[q] = d[p] + 1
                dq.append(q)
    return d


def exact_layers(n, adj, T, s=0):
    """V[t] = set of positions reached from s in exactly t moves."""
    V = [{s}]
    for _ in range(T):
        V.append({q for p in V[-1] for q in adj[p]})
    return V


def undirected_bfs(start, nbrs):
    d = {start: 0}
    dq = deque([start])
    while dq:
        c = dq.popleft()
        for c2 in nbrs(c):
            if c2 not in d:
                d[c2] = d[c] + 1
                dq.append(c2)
    return d


def project(dist, pos):
    best = {}
    for c, k in dist.items():
        q = pos(c)
        if q not in best or k < best[q]:
            best[q] = k
    return best


def truncated(d, T):
    return {q: k for q, k in d.items() if k <= T}


def random_puzzle(n, p, rng):
    adj = [[] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            if a != b and rng.random() < p:
                adj[a].append(b)
    return adj


# ---------- machines ----------

def history_nbrs(adj, T, s=0):
    def top(h):
        return h[-1] if h else s

    def nbrs(h):
        out = []
        if len(h) < T:
            for q in adj[top(h)]:
                out.append(h + (q,))
        if h:
            out.append(h[:-1])
        return out

    return nbrs, top


def plain_layer_nbrs(n, adj, T):
    radj = [[] for _ in range(n)]
    for p in range(n):
        for q in adj[p]:
            radj[q].append(p)

    def nbrs(c):
        p, t = c
        out = []
        if t < T:
            out += [(q, t + 1) for q in adj[p]]
        if t > 0:
            out += [(r, t - 1) for r in radj[p]]
        return out

    return nbrs


def pruned_layer_nbrs(n, adj, T):
    V = exact_layers(n, adj, T)
    radj = [[] for _ in range(n)]
    for p in range(n):
        for q in adj[p]:
            radj[q].append(p)

    def nbrs(c):
        p, t = c
        out = []
        if t < T and p in V[t]:
            out += [(q, t + 1) for q in adj[p]]
        if t > 0:
            out += [(r, t - 1) for r in radj[p] if r in V[t - 1]]
        return out

    return nbrs


def saturated_nbrs(n, adj, L):
    """Layers 0..L-1 and the top layer L; moves inside the top layer along reachable moves."""
    V = exact_layers(n, adj, L)
    R = set(directed_dist(n, adj))
    radj = [[] for _ in range(n)]
    for p in range(n):
        for q in adj[p]:
            radj[q].append(p)

    def ok(p, t):
        return p in R if t == L else p in V[t]

    def nbrs(c):
        p, t = c
        out = []
        if ok(p, t):
            nt = min(t + 1, L)
            out += [(q, nt) for q in adj[p]]
        # reverse moves: from (p, t) back to (r, t') with a forward move (r, t') -> (p, t)
        for r in radj[p]:
            if t == L:
                if r in R:
                    out.append((r, L))
                if L - 1 >= 0 and r in V[L - 1]:
                    out.append((r, L - 1))
            elif t > 0 and r in V[t - 1]:
                out.append((r, t - 1))
        return out

    return nbrs


# ---------- cancellation ----------

def cancel_word(word):
    stack = []
    for made, e in word:
        if not made and stack and stack[-1] == (True, e):
            stack.pop()
        else:
            stack.append((made, e))
    return stack


def random_play_word(start, nbrs, pos, steps, rng, is_forward):
    c = start
    word = []
    for _ in range(steps):
        opts = nbrs(c)
        if not opts:
            break
        c2 = rng.choice(opts)
        e_fwd = is_forward(c, c2)
        if e_fwd:
            word.append((True, (pos(c), pos(c2))))
        else:
            word.append((False, (pos(c2), pos(c))))
        c = c2
    return word


# ---------- checks ----------

def check_all(trials=300, seed=1):
    rng = random.Random(seed)
    stats = dict(history_ok=0, pruned_ok=0, saturated_ok=0, ratchet_ok=0,
                 plain_wrong_set=0, plain_short=0, pruned_unfaithful=0, history_unfaithful=0,
                 total=0)
    size_rows = []
    for _ in range(trials):
        n = rng.randint(3, 6)
        adj = random_puzzle(n, rng.choice([0.2, 0.3, 0.45]), rng)
        T = rng.randint(1, 5)
        dd = directed_dist(n, adj)
        target = truncated(dd, T)
        # walks of length <= T reach exactly the positions with distance <= T, with those lengths
        stats["total"] += 1

        # history machine
        hn, top = history_nbrs(adj, T)
        hd = undirected_bfs((), hn)
        if project(hd, top) == target:
            stats["history_ok"] += 1
        for _ in range(20):
            w = random_play_word((), hn, top, 12, rng, lambda a, b: len(b) > len(a))
            if any(not m for m, _ in cancel_word(w)):
                stats["history_unfaithful"] += 1
                break

        # plain layered copy
        pn = plain_layer_nbrs(n, adj, T)
        pd = project(undirected_bfs((0, 0), pn), lambda c: c[0])
        if set(pd) != set(target):
            stats["plain_wrong_set"] += 1
        elif any(pd[q] < target[q] for q in target):
            stats["plain_short"] += 1

        # pruned layered copy
        qn = pruned_layer_nbrs(n, adj, T)
        qd = undirected_bfs((0, 0), qn)
        if project(qd, lambda c: c[0]) == target:
            stats["pruned_ok"] += 1
        for _ in range(20):
            w = random_play_word((0, 0), qn, lambda c: c[0], 12, rng, lambda a, b: b[1] > a[1])
            if any(not m for m, _ in cancel_word(w)):
                stats["pruned_unfaithful"] += 1
                break

        # saturated layered copy, plays of any length
        L = max(1, max(dd.values()))
        sn = saturated_nbrs(n, adj, L)
        sd = undirected_bfs((0, 0), sn)
        proj = project(sd, lambda c: c[0])
        # every move of the puzzle can be made forward (layer up, or inside the top layer)
        # from every reachable configuration over its start
        every_move = all(
            any(c2[0] == q and (c2[1] == min(c[1] + 1, L)) for c2 in sn(c))
            for c in sd for q in adj[c[0]]
        )
        if proj == dd and every_move:
            stats["saturated_ok"] += 1

        # ratchet with three stops (directed machine)
        def rn(c):
            p, i = c
            return [(q, (i + 1) % 3) for q in adj[p]]
        rreach = undirected_bfs((0, 0), rn)  # BFS along directed moves only
        rproj = project(rreach, lambda c: c[0])
        same_traps = True
        goal = n - 1
        for c in rreach:
            from_c = undirected_bfs(c, rn)
            can_c = any(x[0] == goal for x in from_c)
            can_q = goal in directed_dist(n, adj, c[0])
            same_traps &= (can_c == can_q)
        if rproj == dd and same_traps:
            stats["ratchet_ok"] += 1

        size_rows.append((len(hd), len(qd), len(sd), n, T))
    return stats, size_rows


def spike_family(k):
    """Path a_0 -> ... -> a_{3k} and a_{3j} -> p for j = 1..k. Position p is 3k+1."""
    n = 3 * k + 2
    adj = [[] for _ in range(n)]
    for i in range(3 * k):
        adj[i].append(i + 1)
    p = 3 * k + 1
    for j in range(1, k + 1):
        adj[3 * j].append(p)
    return n, adj, p


def family_report(kmax=8):
    rows = []
    for k in range(1, kmax + 1):
        n, adj, p = spike_family(k)
        T = 3 * k + 1
        qn = pruned_layer_nbrs(n, adj, T)
        qd = undirected_bfs((0, 0), qn)
        copies_p = sum(1 for c in qd if c[0] == p)
        ok = project(qd, lambda c: c[0]) == truncated(directed_dist(n, adj), T)
        rows.append((k, n, T, copies_p, ok))
    return rows


if __name__ == "__main__":
    stats, rows = check_all()
    print("random puzzles checked:", stats["total"])
    for key in ["history_ok", "pruned_ok", "saturated_ok", "ratchet_ok",
                "plain_wrong_set", "plain_short", "history_unfaithful", "pruned_unfaithful"]:
        print(f"  {key}: {stats[key]}")
    avg_h = sum(r[0] for r in rows) / len(rows)
    avg_q = sum(r[1] for r in rows) / len(rows)
    print(f"  mean configurations: history {avg_h:.1f}, pruned layers {avg_q:.1f}")
    print("spike family (k, positions, T, copies over p in pruned machine, exact):")
    for r in family_report():
        print("  ", r)

"""Three solver numbers for any finite puzzle, computed on its whole state graph.

    length    fewest moves from the start to a goal
    switches  fewest changes between two groups of pieces in a shortest solution
    walk      mean length of a guided random walk that ends at the first goal

A puzzle is a start state, a function moves(state) that yields (piece, next state)
and a function goal(state). States need only be hashable.

    from difficulty import measure
    measure(start, moves, goal)

From a shell, read puzzles exported by difficulty.js, one JSON object per line:

    node lab/difficulty.js tilt --seeds 0-9 | python -B lab/difficulty.py

The walk solves the first-step equations of the absorbing Markov chain. Nothing is
sampled. `error` bounds the relative error of the printed mean, see certify().
Background and limits: research/background/player_difficulty.md.
"""
import argparse
from fractions import Fraction
from itertools import combinations
import json
import sys

import numpy as np
from scipy.sparse import csr_matrix, identity, tril
from scipy.sparse.linalg import bicgstab, cg, LinearOperator, splu, spsolve

BONUS = 25          # Jarusek and Pelanek's fitted preference for a step nearer the goal


class Graph:
    """States reachable from the start before any goal. Arcs are (from, to, piece)."""

    def __init__(self, count, arcs, goals, names=None):
        self.count, self.names = count, names
        self.goal = np.zeros(count, bool)
        self.goal[list(goals)] = True
        best = {}
        for a, b, piece in arcs:                    # a walk stops at a goal, and a blocked move is no step
            if a != b and not self.goal[a]:
                best.setdefault((a, b), set()).add(piece)
        self.pieces = best                          # all pieces that can make the same step
        pairs = np.array(sorted(best), dtype=np.int64).reshape(-1, 2)
        self.src, self.dst = pairs[:, 0], pairs[:, 1]
        self.dist = self._distances()
        self.length = int(self.dist[0]) if self.dist[0] >= 0 else None

    def _distances(self):
        order = np.argsort(self.dst, kind="stable")
        source, ends = self.src[order], np.searchsorted(self.dst[order], np.arange(self.count + 1))
        dist = np.full(self.count, -1, np.int64)
        layer, d = np.flatnonzero(self.goal), 0
        while len(layer):
            dist[layer] = d
            found = [source[ends[s]:ends[s + 1]] for s in layer]
            layer = np.unique(np.concatenate(found))
            layer, d = layer[dist[layer] < 0], d + 1
        return dist


def explore(start, moves, goal, cap=2_000_000):
    index, states, arcs, goals = {start: 0}, [start], [], []
    for a, state in enumerate(states):
        if goal(state):
            goals.append(a)
            continue
        for piece, after in moves(state):
            b = index.get(after)
            if b is None:
                if len(states) >= cap:
                    raise ValueError("More than %d states." % cap)
                b = index[after] = len(states)
                states.append(after)
            arcs.append((a, b, piece))
    return Graph(len(states), arcs, goals, states)


def shortest_layers(g):
    """Arcs of all shortest solutions from the start, nearest the start first."""
    out = {}
    for a, b in zip(g.src.tolist(), g.dst.tolist()):
        if g.dist[b] >= 0 and g.dist[b] == g.dist[a] - 1:
            out.setdefault(a, []).append(b)
    layer, layers = {0}, []
    for _ in range(g.length):
        arcs = [(a, b) for a in sorted(layer) for b in out[a]]
        layers.append(arcs)
        layer = {b for _, b in arcs}
    return layers


def switches(g, limit=14):
    """(routes, pieces that move, fewest changes of piece, fewest switches between two groups).

    The two groups split the pieces that move in some shortest solution into halves that
    differ by at most one piece. Every split is tried. The last number is None for a
    puzzle with one moving piece, where no split exists, and above `limit` pieces.
    """
    if g.length == 0:
        return 1, [], 0, None
    layers = shortest_layers(g)
    ways = {0: 1}
    for arcs in layers:
        after = {}
        for a, b in arcs:
            after[b] = after.get(b, 0) + ways[a]
        ways = after
    movers = sorted({p for arcs in layers for a, b in arcs for p in g.pieces[a, b]}, key=str)
    far = 10 ** 6

    def fewest(colors):
        """colors[k][j] is the group of mover k under split j."""
        kinds, splits = int(colors.max()) + 1, colors.shape[1]
        row = {p: colors[k] for k, p in enumerate(movers)}
        col = np.arange(splits)
        score = {0: np.zeros((kinds, splits), int)}
        first = True
        for arcs in layers:
            after = {}
            for a, b in arcs:
                old = score[a]
                changed = old.min(axis=0) + (0 if first else 1)
                for p in g.pieces[a, b]:
                    new = after.setdefault(b, np.full((kinds, splits), far))
                    c = row[p]
                    new[c, col] = np.minimum(new[c, col], np.minimum(old[c, col], changed))
            score, first = after, False
        return int(min(s.min() for s in score.values()))

    n = len(movers)
    changes = fewest(np.arange(n)[:, None])
    if n < 2 or n > limit:
        return sum(ways.values()), movers, changes, None
    halves = [c for c in combinations(range(n), n // 2) if n % 2 or 0 in c]
    colors = np.ones((n, len(halves)), int)
    for j, half in enumerate(halves):
        colors[list(half), j] = 0
    return sum(ways.values()), movers, changes, fewest(colors)


def luck(g):
    """Bits of luck: -log2 of the chance that blind play wins in the fewest moves.

    Blind play takes every different next state with equal chance. The number grows with the
    length and with the moves on offer, and falls with the number of shortest solutions.
    """
    if g.length == 0:
        return 0.0
    offers = np.bincount(g.src, minlength=g.count)
    chance = np.where(g.goal, 1.0, 0.0)
    near = g.dist[g.dst] == g.dist[g.src] - 1
    near &= g.dist[g.dst] >= 0
    src, dst, depth = g.src[near], g.dst[near], g.dist[g.src[near]]
    order = np.argsort(depth, kind="stable")
    src, dst, depth = src[order], dst[order], depth[order]
    ends = np.searchsorted(depth, np.arange(1, g.length + 2))
    lost = 0.0                                      # keep the numbers away from underflow
    for d in range(g.length):
        part = slice(ends[d], ends[d + 1])
        row = np.bincount(src[part], chance[dst[part]], g.count)
        layer = np.unique(src[part])
        row = row[layer] / offers[layer]
        top = row.max()
        chance[layer], lost = row / top, lost - np.log2(top)
    return float(lost - np.log2(chance[0]))


def chain(g, bonus):
    """Integer weights of the guided walk between live states, and their row sums.

    From a state at distance d, a step that gets nearer the goal has weight d + bonus and
    any other step has weight d. A step to a state that can no longer win has weight 0.
    """
    live = (g.dist[g.src] > 0) & (g.dist[g.dst] >= 0)
    src, dst = g.src[live], g.dst[live]
    weight = g.dist[src] + bonus * (g.dist[dst] < g.dist[src])
    total = np.bincount(src, weight, g.count)
    return src, dst, weight, total


def certify(g, bonus, mean):
    """Largest error in the first-step equations.

    If mean(s) differs from 1 + average of mean over the next states by at most e at every
    live state, then mean is within a factor 1 - e to 1 + e of the true expected length.
    """
    src, dst, weight, total = chain(g, bonus)
    inner = g.dist > 0
    average = np.bincount(src, weight * mean[dst], g.count)[inner] / total[inner]
    return float(np.abs(1 + average - mean[inner]).max()) if inner.any() else 0.0


def walk(g, bonus=BONUS):
    """(mean guided walk length from the start, bound on its relative error)."""
    if g.length == 0:
        return 0.0, 0.0
    src, dst, weight, total = chain(g, bonus)
    inner = np.flatnonzero(g.dist > 0)
    place = np.full(g.count, -1)
    place[inner] = np.arange(len(inner))
    keep = place[dst] >= 0
    i, j, p = place[src[keep]], place[dst[keep]], weight[keep] / total[src[keep]]
    step = csr_matrix((p, (i, j)), (len(inner),) * 2)
    back = step.T.tocsr()
    mean, ones = np.zeros(g.count), np.ones(len(inner))
    two_way = step.nnz == back.nnz and (step.multiply(back)).nnz == step.nnz
    if two_way and len(inner) > 3000:
        # With reversible moves the chain is reversible: one weight per distance balances
        # every pair of opposite steps. Rescaled, the system is symmetric and positive.
        d = g.dist[inner]
        depth = np.arange(d.max() + 1, dtype=float)
        log = np.zeros(len(depth))
        for k in range(2, len(depth)):
            log[k] = log[k - 1] + np.log(depth[k - 1]) - np.log(depth[k] + bonus)
        root = (log[d] + np.log(total[inner])) / 2
        even = csr_matrix((p * np.exp(root[i] - root[j]), (i, j)), step.shape)
        system, x = identity(len(inner)) - even, np.zeros(len(inner))
        for _ in range(6):                          # refine until the certificate is small
            rest = ones - (x - step @ x)
            if np.abs(rest).max() < 1e-9:
                break
            scale = np.exp(root - root.max())
            part, _ = cg(system, scale * rest, rtol=1e-13, maxiter=40000)
            good = scale > 0
            x[good] += part[good] / scale[good]
            for _ in range(200):                    # smooth states that the scaling makes tiny
                x = ones + step @ x
    elif len(inner) > 3000:
        # One-way moves. Solve from the goal outward and let an iteration mend the rest.
        order = np.argsort(g.dist[inner], kind="stable")
        system = (identity(len(inner)) - step)[order][:, order].tocsc()
        sweep = splu(tril(system).tocsc(), permc_spec="NATURAL", diag_pivot_thresh=0)
        near, y = LinearOperator(system.shape, sweep.solve), np.zeros(len(inner))
        for _ in range(8):
            rest = 1 - system @ y
            if np.abs(rest).max() < 1e-9:
                break
            part, _ = bicgstab(system, rest, rtol=1e-12, maxiter=4000, M=near)
            y += part
            for _ in range(20):
                y += sweep.solve(1 - system @ y)
        x = np.empty(len(inner))
        x[order] = y
    else:
        x = spsolve((identity(len(inner)) - step).tocsc(), ones)
    mean[inner] = x
    return float(mean[0]), certify(g, bonus, mean)


def walk_exact(g, bonus=BONUS):
    """The same mean as a fraction, by elimination. For small graphs and for tests."""
    src, dst, weight, _ = chain(g, bonus)
    rows = {}
    for a, b, w in zip(src.tolist(), dst.tolist(), weight.tolist()):
        rows.setdefault(a, {})
        if g.dist[b] > 0:
            rows[a][b] = rows[a].get(b, 0) + w
        rows[a][None] = rows[a].get(None, 0) + w    # row sum
    table = {}
    for a, row in rows.items():
        all_ = row.pop(None)
        table[a] = ({b: Fraction(w, all_) for b, w in row.items()}, Fraction(1))
    for s in sorted(table, key=lambda s: -g.dist[s]):       # eliminate far states first
        if s == 0:
            continue
        row, c = table.pop(s)
        scale = 1 / (1 - row.pop(s, Fraction(0)))
        for a, (other, k) in list(table.items()):
            p = other.pop(s, None)
            if p is None:
                continue
            p *= scale
            for b, q in row.items():
                other[b] = other.get(b, 0) + p * q
            table[a] = (other, k + p * c)
    row, c = table[0]
    return c / (1 - row.get(0, Fraction(0)))


def report(g, bonus=BONUS):
    if g.length is None:
        return {"states": g.count, "length": None}
    routes, movers, changes, groups = switches(g)
    mean, error = walk(g, bonus)
    return {"states": g.count, "dead": int((g.dist < 0).sum()), "length": g.length,
            "routes": routes, "movers": len(movers), "changes": changes, "switches": groups,
            "luck": luck(g),
            "walk": mean, "error": error}


def measure(start, moves, goal, bonus=BONUS, cap=2_000_000):
    return report(explore(start, moves, goal, cap), bonus)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--bonus", type=int, default=BONUS)
    parser.add_argument("--json", action="store_true", help="one JSON object per puzzle")
    args = parser.parse_args()
    head = ["states", "dead", "length", "routes", "movers", "changes", "switches", "walk"]
    if not args.json:
        print("%-34s" % "puzzle" + "".join("%9s" % h for h in head))
    for line in sys.stdin:
        item = json.loads(line)
        arcs = zip(item["from"], item["to"], (item["pieces"][k] for k in item["piece"]))
        row = report(Graph(item["states"], arcs, item["goals"]), args.bonus)
        if args.json:
            print(json.dumps({"name": item["name"], **{k: item[k] for k in ("family", "seed", "level", "grade") if k in item}, **row}), flush=True)
        else:
            cells = ["-" if row.get(h) is None else "%.1f" % row[h] if h == "walk" else str(row[h]) for h in head]
            print("%-34s" % item["name"] + "".join("%9s" % c for c in cells), flush=True)


if __name__ == "__main__":
    main()

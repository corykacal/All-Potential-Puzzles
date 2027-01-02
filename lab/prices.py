"""Exact reversible-row score audit. See research/travel/price_lab.md.

python -B lab/prices.py                 # reproduce the small census
python -B lab/prices.py --example 4     # a board needing four backward uses
"""
import argparse
from heapq import heappop, heappush
from itertools import combinations, product
from math import inf
from typing import NamedTuple


class Walk(NamedTuple):
    price: int
    rows: tuple  # signed one-based row numbers, negative for backward uses


class Board:
    """Topologically numbered DAG. Start 0, absorbing goal n-1. Parallel rows allowed."""

    def __init__(self, n, edges, budget):
        if type(n) is not int or n < 2 or type(budget) is not int or budget < 0:
            raise ValueError("Need at least two stations and a nonnegative integer budget.")
        self.n, self.t, self.B = n, n-1, budget
        self.edges = tuple(tuple(e) for e in edges)
        self.out = [[] for _ in range(n)]
        self.into = [[] for _ in range(n)]
        for i, e in enumerate(self.edges):
            if len(e) != 3 or any(type(x) is not int for x in e):
                raise ValueError("Each row needs integer (tail, head, weight).")
            u, v, w = e
            if not (0 <= u < v < n and 0 <= w <= budget):
                raise ValueError("Use topological order and weights from 0 through B.")
            self.out[u].append(i)
            self.into[v].append(i)
        self.prefix = [0]+[inf]*self.t
        self.suffix = [inf]*self.t+[0]
        for u in range(n):
            for i in self.out[u]:
                _, v, w = self.edges[i]
                self.prefix[v] = min(self.prefix[v], self.prefix[u]+w)
        for v in reversed(range(n)):
            for i in self.into[v]:
                u, _, w = self.edges[i]
                self.suffix[u] = min(self.suffix[u], self.suffix[v]+w)

    def prices(self, p):
        if len(p) != self.n or any(type(x) is not int for x in p):
            raise ValueError("Supply one integer potential per vertex.")
        rates = tuple(w+p[v]-p[u] for u, v, w in self.edges)
        if any(c <= 0 for c in rates):
            raise ValueError("Physical row prices must be positive.")
        return rates

    def cap(self, p):
        return self.B+p[-1]-p[0]

    def one(self, p):
        """Least physical price with exactly one reversal, or infinity."""
        self.prices(p)
        return p[-1]-p[0]+min(
            (self.prefix[v]+w+2*(p[v]-p[u])+self.suffix[u]
             for u, v, w in self.edges if v != self.t), default=inf)

    def cheapest_bad(self, p):
        """Dijkstra on (station, ever reversed), using original positive prices."""
        c = self.prices(p)
        queue = [(0, 0, False)]
        dist, parent = {(0, False): 0}, {}
        while queue:
            price, u, bad = heappop(queue)
            state = u, bad
            if price != dist[state]:
                continue
            if u == self.t:
                if not bad:
                    continue  # no departure after first arrival, even on a good path
                rows = []
                while state in parent:
                    state, row = parent[state]
                    rows.append(row)
                return Walk(price, tuple(reversed(rows)))
            for backward, incident in ((False, self.out[u]), (True, self.into[u])):
                for i in incident:
                    v = self.edges[i][0 if backward else 1]
                    nxt = v, bad or backward
                    trial = price+c[i]
                    if trial < dist.get(nxt, inf):
                        dist[nxt] = trial
                        parent[nxt] = state, (-1 if backward else 1)*(i+1)
                        heappush(queue, (trial, *nxt))
        return None

    def safe(self, p):
        bad = self.cheapest_bad(p)
        return bad is None or bad.price > self.cap(p)

    def layers(self, p, k):
        """Independent price minima for exactly 0,1,...,k reversals."""
        if type(k) is not int or k < 0:
            raise ValueError("Negative or noninteger reversal count.")
        rates = self.prices(p)
        dist = [0]+[inf]*self.t
        result = []
        for _ in range(k+1):
            rev = [inf]*self.n
            for u in range(self.t):
                for i in self.out[u]:
                    v = self.edges[i][1]
                    dist[v] = min(dist[v], dist[u]+rates[i])
                for i in self.into[u]:
                    v = self.edges[i][0]
                    rev[v] = min(rev[v], dist[u]+rates[i])
            result.append(dist[-1])
            dist = rev
        return tuple(result)

    def _require_trim(self):
        if any(a+b == inf for a,b in zip(self.prefix, self.suffix)):
            raise ValueError("For potential search, every station must lie on a directed start-to-goal path.")

    def _earliest(self, lower):
        p = [0]
        for v in range(1, self.n):
            p.append(max(p[self.edges[i][0]]+lower[i] for i in self.into[v]))
        return tuple(p)

    def local(self):
        """Reference certificate on *every* row, even those ending at the goal."""
        self._require_trim()
        return self._earliest([(self.B-w)//2+1 for _,_,w in self.edges])

    def optimal(self, *, strict=False):
        """Minimize the cap. Exponential search for small DAGs, exact for integer p.

        strict=True additionally requires a positive potential increment per row.
        """
        self._require_trim()
        lower = []
        for u,v,w in self.edges:
            d = 1 if strict else 1-w
            if v != self.t:
                d = max(d, (self.B-self.prefix[v]-self.suffix[u]-w)//2+1)
            lower.append(d)
        first = self._earliest(lower)
        if self.safe(first):
            return first
        # For fixed target potential, the longest lower-bound path to the
        # target supplies a finite upper limit even when some steps decrease.
        tail = [0]*self.n
        for u in reversed(range(self.t)):
            tail[u] = max(lower[i]+tail[self.edges[i][1]] for i in self.out[u])

        def search(p, target):
            v = len(p)
            if v == self.t:
                candidate = p+(target,)
                return candidate if self.safe(candidate) else None
            lo = max(p[self.edges[i][0]]+lower[i] for i in self.into[v])
            for x in range(lo, target-tail[v]+1):
                result = search(p+(x,), target)
                if result is not None:
                    return result
            return None

        for target in range(first[-1], self.local()[-1]+1):
            result = search((0,), target)
            if result is not None:
                return result
        raise AssertionError("The local certificate must supply a feasible upper bound.")


def chain(k):
    """Sharp family with k reversals and k-1 vertices beyond the B+1 threshold."""
    if type(k) is not int or k < 2:
        raise ValueError("Use k >= 2.")
    b, t = 2*k, k+2
    edges = [(0,k+1,0), *((i,i+1,0) for i in range(1,k+1)), (1,t,0),
             (0,1,b-1), (k+1,t,b-1)]
    return Board(t+1, edges, b), tuple(range(t+1))


def extremal(n, budget):
    """Return a board attaining the sharp local-versus-global cap saving."""
    if type(n) is not int or n < 2 or type(budget) is not int or budget < 0:
        raise ValueError("Need n >= 2 and B >= 0.")
    length, h = n-1, budget//2
    weights = [0]*length
    if budget % 2:
        saving = (h+1)*length+h
        weights = [budget]+[1]*(length-1)
    elif budget:
        saving = h*length+(length-1+budget)//2
        weights[0] = budget
        for i in range(1, 1+(length-1)//2):
            weights[i] = 2
    else:
        saving = 0
    edges = [(i,i+1,w) for i,w in enumerate(weights)]
    if length > 1:
        edges.append((0,length,budget))
    return Board(n, edges, budget), saving


def census(n=4, budget=4, weights=None):
    """All simple forward DAGs on this order, restricted to trimmed solvable boards."""
    pairs = tuple(combinations(range(n), 2))
    options = (None, *range(budget+1)) if weights is None else (None, *weights)
    count, tight, live = 0, 0, 0
    winners = {}
    for choices in product(options, repeat=len(pairs)):
        edges = [(u,v,w) for (u,v), w in zip(pairs, choices) if w is not None]
        g = Board(n, edges, budget)
        if g.prefix[-1] > budget or inf in g.prefix or inf in g.suffix:
            continue
        count += 1
        active = all(g.prefix[u]+w+g.suffix[v]<=budget for u,v,w in edges)
        live += active
        tight += all(x+y<=budget+1 for x,y in zip(g.prefix,g.suffix))
        base = g.local()
        for strict in (False, True):
            best = g.optimal(strict=strict)
            saving = base[-1]-best[-1]
            for key in (("all", "active") if active else ("all",)):
                label = key+(" strict" if strict else "")
                if label not in winners or saving > winners[label][0]:
                    winners[label] = (saving, g.edges, base, best)
    return {"trimmed_solvable":count, "all_arcs_active":live, "within_B_plus_one":tight,
            "winners":winners}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--example", type=int, metavar="K")
    args = parser.parse_args()
    if args.example is None:
        for label, value in census().items():
            print(label, value)
    else:
        board, potential = chain(args.example)
        print("edges", board.edges, "budget", board.B, "potential", potential)
        print("cap", board.cap(potential), "one", board.one(potential))
        print("bad", board.cheapest_bad(potential))
        print("local", board.local(), "optimal", board.optimal())

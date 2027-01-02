# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
"""Short rule lists for boxes of sliders: how long can the shortest solution be?

A box holds N sliders. Each one is in (0) or out (1). A rule names two or three
sliders with a position for each and forbids that they all stand so at once.
A move slides one slider. It is legal when every rule is kept before and after.
In the box of index entry plates_on_rods each rule is one hidden rod.

A rule is written in letters: small for in, capital for out. "aBd" forbids
"a in, b out, d in". A list is written with blanks: "aB bCd".

    python -B lab/rule_puzzles.py show "aBc aCd ..."   measure one list
    python -B lab/rule_puzzles.py best                 measure the stored lists
    python -B lab/rule_puzzles.py prove N M            prove one stored entry
    python -B lab/rule_puzzles.py climb N M SECONDS    look for a longer one
"""
import itertools
import sys
import time

import numpy as np

# IN[i]: the settings of six sliders in which slider i is in, as a bit mask.
IN = [sum(1 << x for x in range(64) if not x >> i & 1) for i in range(6)]


def full(N):
    return (1 << (1 << N)) - 1


def read(text):
    return [tuple((ord(c.lower()) - 97, int(c.isupper())) for c in sorted(w, key=str.lower))
            for w in text.split()]


def write(rules):
    return " ".join("".join(chr((65 if v else 97) + i) for i, v in r) for r in rules)


def mask(rule, N):
    """The settings that a rule forbids."""
    out = full(N)
    for i, v in rule:
        out &= ~IN[i] if v else IN[i]
    return out


def all_rules(N):
    return [tuple(zip(P, v)) for w in (2, 3) for P in itertools.combinations(range(N), w)
            for v in itertools.product((0, 1), repeat=w)]


def near(S, N):
    """All settings one slide away from a setting in S. Works on ints and arrays."""
    out = S & 0
    for i in range(N):
        lo = IN[i] & full(N)
        out |= (S & lo) << (1 << i) | S >> (1 << i) & lo
    return out


# ---------------------------------------------------------------- many boxes at once

def kind(N):
    return np.uint64 if N == 6 else np.uint32


def walk(A, N, goal):
    """Breadth-first search from "all in" in every box of the array A.
    Returns the distance to the goal bit (0: never), the layers and what was reached."""
    seen = np.ones_like(A)
    layers, dist = [seen], np.zeros(len(A), np.int16)
    while True:
        new = near(layers[-1], N) & A & ~seen
        if not new.any():
            return dist, layers, seen
        dist[new & goal != 0] = len(layers)
        seen = seen | new
        layers.append(new)


def inner(dist, layers, N, goal, liking):
    """The settings strictly inside one shortest solution of each box."""
    at, out = np.full_like(layers[0], goal), np.zeros_like(layers[0])
    for k in range(len(layers) - 2, 0, -1):
        on = dist > k
        back = near(at, N) & layers[k]
        good = back & liking
        back = np.where(good != 0, good, back)
        at = np.where(on, back & (~back + 1), at)
        out |= np.where(on, at, 0)
    return out


def changes(n):
    """Swaps of neighbours that run through all orders of n things."""
    if n < 2:
        return []
    out, less = [], changes(n - 1)
    for k in range(len(less) + 1):
        out += list(range(n - 1))[::-1 if k % 2 == 0 else 1]
        if k < len(less):
            out.append(less[k] + (k % 2 == 0))
    return out


def name(A, N, h):
    """One number for all boxes that differ only in the names of the sliders, or in
    which end is the start. The first h sliders move to reach the goal."""
    def swap(A, i):
        x = (A >> (1 << i) ^ A) & (~IN[i] & IN[i + 1] & full(N))
        return A ^ x ^ x << (1 << i)
    turned = A
    for i in range(h):
        lo = IN[i] & full(N)
        turned = (turned & lo) << (1 << i) | turned >> (1 << i) & lo
    best = np.minimum(A, turned)
    first, second = changes(h), [h + i for i in changes(N - h)]
    for B in (A, turned):
        for outer in [None] + first:
            if outer is not None:
                B = swap(B, outer)
                best = np.minimum(best, B)
            for i in second:
                B = swap(B, i)
                best = np.minimum(best, B)
    return best


def search(N, M, h, L, say=None, piece=1 << 14):
    """A list of at most M rules with a shortest solution of at least L moves from
    "all in" to "the first h sliders out", or None when no such list exists.

    While the distance is below L some rule must forbid a setting inside each
    shortest solution. So take one shortest solution and try every such rule."""
    T, goal = kind(N), 1 << (1 << h) - 1
    rules = [r for r in all_rules(N) if not mask(r, N) & (1 | goal)]
    R = np.array([mask(r, N) for r in rules], T)
    likings = [full(N)] + [int(x) & full(N) for x in
                           np.random.default_rng(1).integers(0, 1 << 63, 5, np.uint64) * 2]
    A, lists = np.array([full(N)], T), np.zeros((1, 0), np.uint8)
    for left in range(M, 0, -1):
        found = {}
        keys, boxes, names = [], [], []
        for at in range(0, len(A), piece):
            B, old = A[at:at + piece], lists[at:at + piece]
            dist, layers, _ = walk(B, N, goal)
            if at == 0 and left == M and dist[0] >= L:
                return []
            inside = np.array([inner(dist, layers, N, goal, w) for w in likings], T)
            hit = (inside[:, :, None] & R) != 0
            if left == 1:
                hit = hit.all(0)
            else:
                hit = hit[hit.sum(2).argmin(0), np.arange(len(B))]
            i, j = np.nonzero(hit)
            for cut in range(0, len(i), 1 << 18):
                a, b = i[cut:cut + (1 << 18)], j[cut:cut + (1 << 18)]
                C = B[a] & ~R[b]
                dist, _, seen = walk(C, N, goal)
                if (dist >= L).any():
                    k = int(dist.argmax())
                    return [rules[r] for r in old[a[k]]] + [rules[b[k]]]
                if left > 1:
                    ok = dist > 0
                    C, a, b = seen[ok], a[ok], b[ok]
                    key, first = np.unique(name(C, N, h), return_index=True)
                    keys.append(key)
                    boxes.append(C[first])
                    names.append(np.column_stack([old[a[first]], b[first].astype(np.uint8)]))
        if left == 1 or not keys:
            return None
        _, first = np.unique(np.concatenate(keys), return_index=True)
        A, lists = np.concatenate(boxes)[first], np.concatenate(names)[first]
        if say:
            say(f"  N={N} h={h} L={L}: {len(A)} boxes after {M - left + 1} rules")
    return None


def longest(N, M, L, out=False, say=None):
    """Raise the length L while a longer shortest solution exists. Returns the largest
    length with a list. With out=True only the goal "all out" counts.

    If some shortest solution has L or more moves, its first L moves are one with
    exactly L. They end with h sliders out, and h and L are both even or both odd."""
    best = None
    while True:
        L += 1
        for h in [N] if out else range(N, 0, -1):
            if h <= L and (h - L) % 2 == 0:
                r = search(N, M, h, L, say)
                if r is not None:
                    best = r
                    break
        else:
            if not out or (N - L) % 2 == 0:
                return L - 1 - out, best


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "table":
        # table N M1 M2 [out]: exact values, printed one by one
        N, low, high = map(int, a[1:4])
        L = N
        for M in range(low, high + 1):
            t = time.time()
            L, r = longest(N, M, L - 1 - (a[-1] == "out"), a[-1] == "out")
            print(N, M, L, write(r), round(time.time() - t, 1), "s", flush=True)
    if a[0] == "search":
        N, M, h, L = map(int, a[1:])
        t = time.time()
        r = search(N, M, h, L, print)
        print(None if r is None else write(r), round(time.time() - t, 1), "s")

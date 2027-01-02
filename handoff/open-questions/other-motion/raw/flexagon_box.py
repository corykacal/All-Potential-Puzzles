"""Boxes of two-place plates for trees of triangles. Two plates for each triangle hold a pointer to
one of its corners, and each corner that two triangles share needs at most two rules."""
import itertools
import random
import sys

POINT = {0: [(0, 0)], 1: [(0, 1), (1, 1)], 2: [(1, 0)]}
AT = {0: [[(0, 0)], [(1, 0)]], 1: [[(1, 1)]], 2: [[(0, 1)], [(1, 0)]]}


def tree(t, rng):
    """Triangles as lists of three corners. The first corner is the old one, if there is one."""
    tris, free, n = [(0, 1, 2)], [0, 1, 2], 3
    for _ in range(t - 1):
        e = free.pop(rng.randrange(len(free)))
        tris.append((e, n, n + 1))
        free += [n, n + 1]
        n += 2
    return tris


def rules(tris):
    """At a shared corner one of the two triangles has to point to it. The younger triangle
    names it with one plate."""
    seats = {}
    for i, T in enumerate(tris):
        for c, e in enumerate(T):
            # corner number 1 is cheap. A later triangle uses it for its old corner.
            c = c if i == 0 else {0: 1, 1: 0, 2: 2}[c]
            seats.setdefault(e, []).append((i, c))
    out = []
    for e, s in seats.items():
        if len(s) == 2:
            (i, c), (j, d) = s
            for a in AT[c]:
                for b in AT[d]:
                    out.append([(2 * i + k, v) for k, v in a] + [(2 * j + k, v) for k, v in b])
    return out, seats


def check(tris):
    t = len(tris)
    R, seats = rules(tris)
    n = 2 * t + 1
    legal = {}
    for s in itertools.product((0, 1), repeat=2 * t):
        if all(any(s[i] == v for i, v in r) for r in R):
            hit = [e for e, q in seats.items()
                   if all((s[2 * i], s[2 * i + 1]) in POINT[c] for i, c in q)]
            assert len(hit) == 1
            legal[s] = hit[0]
    near = {e: {f for T in tris if e in T for f in T} - {e} for e in range(n)}
    assert set(legal.values()) == set(range(n))
    for s in legal:
        # everything that one change can reach, with still moves before it
        seen, line, got = {s}, [s], set()
        while line:
            a = line.pop()
            for i in range(2 * t):
                b = a[:i] + (1 - a[i],) + a[i + 1:]
                if b in legal:
                    if legal[b] != legal[s]:
                        got.add(legal[b])
                    elif b not in seen:
                        seen.add(b)
                        line.append(b)
        assert got == near[legal[s]], (got, near[legal[s]])
    return len(R)


if __name__ == "__main__":
    rng = random.Random(1)
    for t in range(1, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 7):
        print(t, "triangles:", 2 * t, "plates,", sorted({check(tree(t, rng)) for _ in range(12)}), "rods")

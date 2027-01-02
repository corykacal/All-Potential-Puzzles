"""Pinch flexes of a hexaflexagon as moves on a pair of stacks. Prints, for each number of faces,
the number of states, flexes, flexagons and different puzzles, and checks the predicted graph."""
import sys
from functools import lru_cache
from collections import deque


def turn(p):
    return (p[1], p[0]) if isinstance(p[0], int) else (turn(p[1]), turn(p[0]))


def up(p):
    return p[0] if isinstance(p[0], int) else up(p[0])


def down(p):
    return p[1] if isinstance(p[1], int) else down(p[1])


def split(p):
    return not isinstance(p[0], int)


def steps(s):
    """The pinch flexes. `False` marks turning the ring by one sixth, which shows the same."""
    p, q = s
    yield (q, p), False
    if split(p):
        yield (turn(p[0]), (p[1], turn(q))), True
    if split(q):
        yield ((turn(p), q[0]), turn(q[1])), True


def look(s):
    return up(s[0]), down(s[0])


@lru_cache(None)
def shapes(n):
    return [None] if n == 1 else [(a, b) for k in range(1, n) for a in shapes(k) for b in shapes(n - k)]


def paint(shape, u, d, fresh):
    """Give every hidden face its own number."""
    if shape is None:
        return (u, d)
    c = next(fresh)
    return (paint(shape[0], u, c, fresh), paint(shape[1], c, d, fresh))


def strip(p, s=True):
    if not split(p):
        return [p if s else (p[1], p[0])]
    a, b = strip(p[0], not s), strip(p[1], not s)
    return a + b if s else b + a


def graph(start):
    seen, line, edges = {start}, deque([start]), set()
    while line:
        s = line.popleft()
        assert look(s) == (up(s[1]), down(s[1]))
        for t, visible in steps(s):
            assert (look(t) != look(s)) == visible
            if visible:
                edges.add(frozenset((look(s), look(t))))
            a, b = strip(s[0]) + strip(s[1]), strip(t[0]) + strip(t[1])
            assert any(a[i:] + a[:i] == b for i in range(len(a)))
            if t not in seen:
                seen.add(t)
                line.append(t)
    return {look(s) for s in seen}, edges, seen


def triangle_tree(nodes, edges):
    """Take off a triangle with two corners of degree two again and again."""
    near = {v: set() for v in nodes}
    for e in edges:
        a, b = e
        near[a].add(b), near[b].add(a)
    if any(len(near[v]) > 4 for v in near):
        return False
    while len(near) > 1:
        for v in near:
            if len(near[v]) == 2:
                a, b = near[v]
                if b in near[a] and min(len(near[a]), len(near[b])) == 2:
                    w = a if len(near[a]) == 2 else b
                    for x in (v, w):
                        for y in near.pop(x):
                            if y in near:
                                near[y].discard(x)
                    break
        else:
            return False
    return True


def shape_key(nodes, edges):
    """The same for two triangle trees exactly when they are the same graph."""
    near = {v: set() for v in nodes}
    for e in edges:
        a, b = e
        near[a].add(b), near[b].add(a)

    def below(v, old):
        rest, out = near[v] - old, []
        while rest:
            a = rest.pop()
            b = next(x for x in rest if x in near[a])
            rest.discard(b)
            out.append(tuple(sorted((below(a, {v, b}), below(b, {v, a})))))
        return tuple(sorted(out))

    return min(below(v, set()) for v in near)


def flexagons(n):
    """One for each pair of stacks with n sheets."""
    for k in range(1, n):
        for a in shapes(k):
            for b in shapes(n - k):
                fresh = iter(range(3, 10 ** 6))
                yield paint(a, 1, 2, fresh), paint(b, 1, 2, fresh)


def census(n):
    keys = set()
    for s in flexagons(n):
        nodes, edges, seen = graph(s)
        assert len(nodes) == 2 * n - 3 and len(edges) == 3 * n - 6
        assert len(seen) == (2 * len(nodes) if n > 2 else 1)
        assert triangle_tree(nodes, edges)
        keys.add(shape_key(nodes, edges))
    return keys


if __name__ == "__main__":
    for n in range(2, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 9):
        print(n, "faces:", 2 * n - 3, "positions,", 3 * n - 6, "flexes,", len(census(n)), "puzzles")

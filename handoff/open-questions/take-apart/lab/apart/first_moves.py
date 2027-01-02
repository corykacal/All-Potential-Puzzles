"""The groups of parts that can make the first step, and solids for every pattern of contacts.

A part is a set of cubes (x, y, z). An assembly is a list of parts. Arrows are pairs (p, q): a cube
of p has a cube of q as its next neighbour in the plus direction of an axis, so p pushes q.
Run this file for the checks that research/apart/moving_together.md cites.
"""
from itertools import combinations, permutations, product
import random

AXES = (0, 1, 2)


def shifted(cell, axis, by=1):
    return cell[:axis] + (cell[axis] + by,) + cell[axis + 1:]


def connected(part):
    part = set(part)
    todo = [next(iter(part))]
    seen = set(todo)
    while todo:
        c = todo.pop()
        for a in range(len(c)):
            for s in (1, -1):
                d = shifted(c, a, s)
                if d in part and d not in seen:
                    seen.add(d)
                    todo.append(d)
    return len(seen) == len(part)


def owners(parts):
    """Cube -> part, or None if two parts share a cube."""
    own = {}
    for p, cells in enumerate(parts):
        for c in cells:
            if c in own:
                return None
            own[c] = p
    return own


def arrows(parts):
    """For every axis the pairs (p, q) such that p pushes q in the plus direction."""
    own = owners(parts)
    dim = len(next(iter(own)))
    out = [set() for _ in range(dim)]
    for c, p in own.items():
        for a in range(dim):
            q = own.get(shifted(c, a))
            if q is not None and q != p:
                out[a].add((p, q))
    return out


def can_step(parts, group, axis, by):
    """Move the group by one cube and look for a shared cube. This uses no theory."""
    moved = [{shifted(c, axis, by) for c in cells} if p in group else set(cells)
             for p, cells in enumerate(parts)]
    return owners(moved) is not None


def groups(n):
    return [frozenset(s) for k in range(n + 1) for s in combinations(range(n), k)]


def closed(n, arr):
    """The groups that no arrow leaves."""
    return {s for s in groups(n) if all(q in s for p, q in arr if p in s)}


def movable(parts):
    """All groups that can make one step, by trying every one of them."""
    n = len(parts)
    dim = len(next(iter(parts[0])))
    return {s for s in groups(n) for a in range(dim) for by in (1, -1) if can_step(parts, s, a, by)}


def three_layers(n, push):
    """Connected solids with exactly the arrows push[0], push[1], push[2] in the box
    (3n-1) x (3n-1) x 3. Part p is a low bar along x, a high bar along y and the cube between
    them. The low bar of p and the high bar of q pass each other with one empty cube between."""
    rx, ry, rz = push
    parts = []
    for p in range(n):
        s = {(x, 3 * p, 0) for x in range(3 * n - 1)}
        s |= {(3 * p + 1, y, 2) for y in range(3 * n - 1)}
        s.add((3 * p + 1, 3 * p, 1))
        for q in range(n):
            if (p, q) in rz:
                s.add((3 * q + 1, 3 * p, 1))
            if (p, q) in rx:
                s |= {(3 * q, 3 * p, 1), (3 * q, 3 * p, 2)}
            if (q, p) in ry:
                s |= {(3 * p + 1, 3 * q + 1, 1), (3 * p + 1, 3 * q + 1, 0)}
        parts.append(s)
    return parts


def check_solids(n, push):
    parts = three_layers(n, push)
    assert owners(parts) is not None
    assert all(connected(p) for p in parts)
    assert arrows(parts) == [set(r) for r in push]
    return parts


def generators(family, n):
    """Arrows (p, q) such that every group of the family with p has q."""
    return {(p, q) for p in range(n) for q in range(n)
            if p != q and all(q in s for s in family if p in s)}


def test_law(n, tries, seed=1):
    """In random assemblies the groups that can step are the ones that no arrow leaves."""
    rng = random.Random(seed)
    for _ in range(tries):
        size = rng.randint(2, 4)
        cells = list(product(range(size), repeat=3))
        parts = [set() for _ in range(n)]
        for c in cells:
            k = rng.randint(0, n + 1)
            if k < n:
                parts[k].add(c)
        if not all(parts):
            continue
        arr = arrows(parts)
        for a in AXES:
            up = {s for s in groups(n) if can_step(parts, s, a, 1)}
            down = {s for s in groups(n) if can_step(parts, s, a, -1)}
            assert up == closed(n, arr[a])
            assert down == {frozenset(range(n)) - s for s in up}


def test_every_triple(n):
    pairs = list(permutations(range(n), 2))
    relations = [frozenset(r) for k in range(len(pairs) + 1) for r in combinations(pairs, k)]
    count = 0
    for push in product(relations, repeat=3):
        check_solids(n, push)
        count += 1
    return count


def test_random_triples(n, tries, seed=1):
    rng = random.Random(seed)
    pairs = list(permutations(range(n), 2))
    for _ in range(tries):
        chance = rng.random()
        check_solids(n, [{r for r in pairs if rng.random() < chance} for _ in AXES])


def halves(n, splits):
    """Arrows that make both sides of splits[a] move as one body along the axis a."""
    out = []
    for s in splits:
        out.append({(p, q) for p in range(n) for q in range(n)
                    if p != q and not (p in s and q not in s)})
    return out


if __name__ == "__main__":
    test_law(4, 300)
    print("law checked on random assemblies of 4 parts")
    print("triples of digraphs on 2 parts:", test_every_triple(2))
    print("triples of digraphs on 3 parts:", test_every_triple(3))
    for n in (4, 5, 6, 8):
        test_random_triples(n, 200)
    print("random triples on 4, 5, 6 and 8 parts built")
    four = check_solids(4, halves(4, [{0, 1}, {0, 2}, {0, 3}]))
    sizes = sorted(len(s) for s in movable(four))
    print("four parts, sizes of the groups that can step:", sizes)
    assert sizes == [0] + [2] * 6 + [4]

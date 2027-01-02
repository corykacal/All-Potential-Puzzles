"""Check census.cpp against a slow program that uses only the definitions.

The slow program keeps the whole state of a play: the places of all parts and the set of parts that are off.
It never uses that the rest can go back home. Run: python3 -B test_census.py
"""
import itertools
import os
import random
import subprocess
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
DIRS = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]


def build():
    exe = os.path.join(tempfile.mkdtemp(), "census")
    subprocess.run(["g++", "-O2", "-std=c++17", "-o", exe, os.path.join(HERE, "census.cpp")], check=True)
    return exe


def connected(cells):
    cells = set(cells)
    todo = [cells.pop()]
    while todo:
        c = todo.pop()
        for d in DIRS:
            n = tuple(a + b for a, b in zip(c, d))
            if n in cells:
                cells.remove(n)
                todo.append(n)
    return not cells


def labelings(cells, k):
    """Every way to split the cells into exactly k named-by-first-use connected parts."""
    def go(i, word, used):
        if i == len(cells):
            if used == k and all(connected([c for c, w in zip(cells, word) if w == j]) for j in range(k)):
                yield tuple(word)
            return
        for j in range(min(used + 1, k)):
            yield from go(i + 1, word + [j], max(used, j + 1))
    yield from go(0, [], 0)


def picture(cells, word):
    at = dict(zip(cells, word))
    L = [max(c[d] for c in cells) + 1 for d in range(3)]
    return " ".join("/".join("".join("ABCDEFGH"[at[x, y, z]] if (x, y, z) in at else "." for x in range(L[0]))
                             for y in range(L[1])) for z in range(L[2]))


def turns(size):
    for p in itertools.permutations(range(3)):
        for s in itertools.product((0, 1), repeat=3):
            if tuple(size[p[d]] for d in range(3)) == tuple(size):
                yield lambda c, p=p, s=s: tuple(size[d] - 1 - c[p[d]] if s[d] else c[p[d]] for d in range(3))


def classes(size, k, holes=0):
    """One cut for every class under the symmetries of the box."""
    box = list(itertools.product(*map(range, size)))
    seen, out, fixed = set(), [], 0
    for h in itertools.combinations(box, holes):
        cells = [c for c in box if c not in h]
        if [max(c[d] for c in cells) - min(c[d] for c in cells) + 1 for d in range(3)] != list(size):
            continue
        for w in labelings(cells, k):
            fixed += 1
            key = frozenset(frozenset(c for c, j in zip(cells, w) if j == i) for i in range(k))
            if key in seen:
                continue
            for t in turns(size):
                seen.add(frozenset(frozenset(map(t, part)) for part in key))
            out.append((cells, w))
    return out, fixed


def raw(cells, word, k, held, singles):
    """All sets that can be off, with every group move, the held part never moving."""
    L = [max(c[d] for c in cells) + 1 for d in range(3)]
    parts = [[c for c, w in zip(cells, word) if w == j] for j in range(k)]

    def at(j, t):
        return {(c[0] + t[0], c[1] + t[1], c[2] + t[2]) for c in parts[j]}

    def inside(s):
        return any(all(0 <= c[d] < L[d] for d in range(3)) for c in s)
    start = tuple((0, 0, 0) for _ in range(k))
    seen, todo, offs = {start}, [start], {0}
    while todo:
        s = todo.pop()
        here = [j for j in range(k) if s[j] is not None]
        body = {j: at(j, s[j]) for j in here}
        loose = [j for j in here if j != held]
        for n in range(1, len(loose) + 1):
            for g in itertools.combinations(loose, n):
                rest = set().union(*(body[j] for j in here if j not in g))
                mine = set().union(*(body[j] for j in g))
                for d in DIRS:
                    far = [all((c[0] + d[0] * m, c[1] + d[1] * m, c[2] + d[2] * m) not in rest for c in mine)
                           for m in range(1, 3 * max(L) + 1)]
                    if not far[0]:
                        continue
                    nxt = []
                    if all(far) and (n == 1 or not singles):
                        nxt.append(tuple(None if j in g else s[j] for j in range(k)))
                    t = tuple(tuple(a + b for a, b in zip(s[j], d)) if j in g else s[j] for j in range(k))
                    if all(inside(at(j, t[j])) for j in g):
                        nxt.append(t)
                    for t in nxt:
                        if t not in seen:
                            seen.add(t)
                            todo.append(t)
                            offs.add(sum(1 << j for j in range(k) if t[j] is None))
    return sum(1 << s for s in offs)


def raw_steps(cells, word, k):
    at, res = dict(zip(cells, word)), 0
    for g in range(1, 2 ** k - 1):
        for d in DIRS:
            if all((g >> at.get(tuple(a + b for a, b in zip(c, d)), j)) & 1 for c, j in at.items() if g >> j & 1):
                res |= 1 << g
    return res


def main():
    exe = build()
    random.seed(1)
    want = {((2, 2, 2), 2, 0): (6, 63), ((2, 2, 2), 3, 0): (12, 268), ((2, 2, 2), 4, 0): (14, 345),
            ((2, 2, 3), 2, 0): (48, 462), ((2, 2, 3), 3, 0): (343, 4695)}
    todo = [((2, 2, 2), 2, 0, None), ((2, 2, 2), 3, 0, None), ((2, 2, 2), 4, 0, 4), ((2, 2, 2), 3, 1, None), ((2, 2, 3), 2, 0, None),
            ((2, 2, 3), 2, 1, None), ((2, 2, 3), 3, 0, 60), ((2, 2, 3), 3, 2, 40), ((1, 4, 4), 3, 1, 15), ((1, 3, 3), 3, 1, None)]
    checked = 0
    for size, k, holes, sample in todo:
        cl, fixed = classes(size, k, holes)
        line = subprocess.run([exe, "box", *map(str, size), str(holes), str(k), str(k)], capture_output=True, text=True).stdout
        total = [x for x in line.splitlines() if x.startswith("total")][0].split(",")
        assert (len(cl), fixed) == (int(total[3]), int(total[4])), (size, k, holes, len(cl), fixed, total)
        if (size, k, holes) in want:
            assert want[size, k, holes] == (len(cl), fixed)
        if sample:
            cl = random.sample(cl, min(sample, len(cl)))
        pics = [picture(c, w) for c, w in cl]
        rows = subprocess.run([exe, "table"], input="\n".join(pics) + "\n", capture_output=True, text=True).stdout.splitlines()
        assert len(rows) == len(cl)
        for (c, w), row in zip(cl, rows):
            f = row.split(";")
            assert int(f[2]) == raw_steps(c, w, k), row
            for r in range(k):
                one, grp = map(int, f[4 + r].split(","))
                assert raw(c, w, k, r, True) == one, (row, r)
                assert raw(c, w, k, r, False) == grp, (row, r)
            checked += 1
        print(size, k, holes, "ok", len(cl), flush=True)
    print("puzzles checked against the slow program:", checked)


if __name__ == "__main__":
    main()

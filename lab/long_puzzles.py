"""Check the rules of proofs/LongPuzzles.lean by exhaustive search.

  python -B lab/long_puzzles.py [most rings, default 6]

Plates with two places: ring i (shown), latch j of ring j + 1 (hidden) and flag j
(hidden), which says that the rings 0 to j + 1 are out. One hidden rod for each
rule, and a rule is a list of (plate, place) of which one must hold.

For each number of rings the program checks
* that every reading of the rings occurs, and that its hidden arrangements are
  joined by moves of hidden plates alone,
* that the moves of a ring are exactly those of the Chinese rings,
* that the shortest way from "all out" to "only the last ring on" changes the
  rings exactly 2^n - 1 times,
* that for every L there are two arrangements of the rings exactly L changes
  apart, with the smallest number of rings that has 2^n > L.
It also prints the shortest count when slides of hidden plates count as well.
"""
import sys
from collections import deque


def plates(n):
    return ([("ring", i) for i in range(n)] + [("latch", j) for j in range(n - 1)]
            + [("flag", j) for j in range(n - 3)])


def rules(n):
    def clear(j):
        return (("ring", 0), 0) if j == 0 else (("flag", j - 1), 1)
    out = []
    for j in range(n - 1):
        out.append([(("ring", j + 1), 0), (("latch", j), 1)])
        out.append([(("latch", j), 0), (("ring", j + 1), 1), (("ring", j), 1)])
    for j in range(n - 2):
        out.append([(("latch", j + 1), 0), (("ring", j + 2), 1), clear(j)])
    for j in range(n - 3):
        out.append([(("flag", j), 0), (("ring", j + 1), 0)])
        out.append([(("flag", j), 0), clear(j)])
    return out


def search(n):
    """The legal arrangements, their neighbors, and the class of each under hidden moves."""
    names = plates(n)
    at = {p: i for i, p in enumerate(names)}
    clauses = [[(at[p], v) for p, v in rule] for rule in rules(n)]
    legal = [s for s in range(1 << len(names))
             if all(any((s >> i & 1) == v for i, v in c) for c in clauses)]
    inside = set(legal)
    kind = {}
    for s in legal:
        if s not in kind:
            kind[s] = s
            todo = [s]
            while todo:
                t = todo.pop()
                for i in range(n, len(names)):
                    u = t ^ (1 << i)
                    if u in inside and u not in kind:
                        kind[u] = s
                        todo.append(u)
    return names, legal, inside, kind


def distances(n, size, inside, start, hidden_free):
    """Fewest moves from the reading `start` to every arrangement."""
    far = {s: 0 for s in inside if s & ((1 << n) - 1) == start}
    line = deque(far)
    while line:
        s = line.popleft()
        for i in range(size):
            u = s ^ (1 << i)
            if u in inside:
                cost = 0 if hidden_free and i >= n else 1
                if u not in far or far[u] > far[s] + cost:
                    far[u] = far[s] + cost
                    (line.append if cost else line.appendleft)(u)
    return far


def check(n):
    names, legal, inside, kind = search(n)
    shown = (1 << n) - 1
    classes = {}
    for s in legal:
        classes.setdefault(s & shown, set()).add(kind[s])
    assert len(classes) == 1 << n and all(len(c) == 1 for c in classes.values())
    moves = {(s & shown, i) for s in legal for i in range(n) if s ^ (1 << i) in inside}
    rings = {(x, i) for x in range(1 << n) for i in range(n)
             if i == 0 or (x >> (i - 1) & 1 and x & ((1 << (i - 1)) - 1) == 0)}
    assert moves == rings
    goal = 1 << (n - 1)
    far = distances(n, len(names), inside, 0, True)
    length = {far[s] for s in legal if s & shown == goal}
    assert length == {2 ** n - 1}
    lengths = {min(far[s] for s in legal if s & shown == x) for x in classes}
    assert lengths == set(range(2 ** n))
    every = distances(n, len(names), inside, 0, False)
    return len(names), len(rules(n)), min(every[s] for s in legal if s & shown == goal)


def main():
    most = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    print("rings plates rods parts shown-changes all-plates")
    for n in range(1, most + 1):
        p, r, full = check(n)
        print("%5d %6d %4d %5d %13d %10d" % (n, p, r, p + r, 2 ** n - 1, full))
    print("all checks passed")


if __name__ == "__main__":
    main()

"""Combinations of features that no puzzle of the sample has, and the smallest puzzles that fill them.

A kind is a combination of six plain features (see kind below). The program lists the
kinds that real puzzles occupy, then looks for the smallest piece puzzle of every other
kind. A piece puzzle is a set of positions in which every move changes the place of one
piece. All piece puzzles with at most five positions are tried. Larger ones are drawn at
random, so for them the number of positions is only the smallest found.
See research/universal/raw_type_census.md.

  python -B lab/raw_types_holes.py                 occupied kinds and holes
  python -B lab/raw_types_holes.py --search 120    also search: ten minutes for all small ones, then 120 s at random
"""

import argparse
import csv
import os
import random
import time
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

import raw_types as R

WORDS = [{"undo": "every move can be undone", "safe": "one-way moves but never lost", "trap": "can be lost"},
         {1: "one shortest solution", 0: "several shortest solutions"},
         {1: "no odd loop", 0: "an odd loop"},
         {1: "a loop that is not two moves swapped", 0: "no loop but two moves swapped"},
         {1: "a piece has to come back", 0: "no piece comes back"},
         {1: "fewer positions when worked backward", 0: "not fewer backward"}]


def kind(f):
    """The six features of a fingerprint or of a row of the table."""
    get = {k: int(f[k]) for k in ("reversible", "dead_ends", "solutions", "two_colour", "loops", "comebacks", "behind", "ahead")}
    return ("undo" if get["reversible"] else "trap" if get["dead_ends"] else "safe",
            int(get["solutions"] == 1), get["two_colour"], int(get["loops"] > 0), int(get["comebacks"] > 0),
            int(get["behind"] < get["ahead"]))


def possible(k):
    """If every loop comes from swapping two moves then no loop is odd, since each
    swap closes a loop of four moves."""
    return k[2] or k[3]


def all_kinds():
    return [k for k in product(("undo", "safe", "trap"), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)) if possible(k)]


def words(k):
    return ", ".join(w[x] for w, x in zip(WORDS, k))


def small_kind(n, moves, start, goal):
    """Kind of a puzzle given by (from, to, piece, name), or None if it is no puzzle."""
    out = [[] for _ in range(n)]
    for a, b, piece, name in moves:
        out[a].append((name, piece, b))
    if not out[start]:
        return None
    g = R.Graph(R.Puzzle("x", "x", start, {goal}, out.__getitem__))
    if g.n < n:
        return None
    end = g.states.index(goal)
    ahead, back = R.spread(g.out, [0]), R.spread(g.into, [end])
    length = back[0]
    if length is None:
        return None
    ways = {0: 1}
    for d in range(length):
        nxt = Counter()
        for p, w in ways.items():
            for q in g.out[p]:
                if back[q] == length - d - 1:
                    nxt[q] += w
        ways = nxt
    f = dict(reversible=g.reversible, dead_ends=sum(b is None for b in back), solutions=ways[end],
             two_colour=R.two_colourable(g), loops=R.loops(g)[1], comebacks=R.best_solution(g, ahead, back)[1],
             behind=sum(b is not None and b < length for b in back), ahead=sum(a < length for a in ahead))
    return kind(f), length


def boards(n, pieces=3):
    """All connected sets of n positions of at most three pieces, up to renaming."""
    def near(p):
        for i in range(pieces):
            for v in range(n):
                if v != p[i]:
                    yield p[:i] + (v,) + p[i + 1:]

    def canonical(s):
        best = None
        for order in permutations(range(pieces)):
            for first in permutations(sorted(s)):
                names = [{} for _ in order]
                code = tuple(tuple(names[j].setdefault(p[i], len(names[j])) for j, i in enumerate(order)) for p in first)
                if best is None or code < best:
                    best = code
        return best
    level = {((0,) * pieces,)}
    for _ in range(n - 1):
        level = {canonical(s + (q,)) for s in level for p in s for q in near(p) if q not in s}
    return sorted(level)


def links(s):
    found = []
    for a, b in combinations(range(len(s)), 2):
        d = [i for i in range(len(s[a])) if s[a][i] != s[b][i]]
        if len(d) == 1:
            found.append((a, b, d[0]))
    return found


def arrows(s, edges, ways):
    """ways: 0 no move, 1 forward only, 2 back only, 3 both."""
    moves = []
    for (a, b, i), w in zip(edges, ways):
        if w & 1:
            moves.append((a, b, i, (i, s[a][i], s[b][i])))
        if w & 2:
            moves.append((b, a, i, (i, s[b][i], s[a][i])))
    return moves


def exhaust(n, found):
    """Try every piece puzzle with n positions."""
    tried = 0
    for s in boards(n):
        edges = links(s)
        single = len({i for _, _, i in edges}) == 1
        for ways in product(range(4), repeat=len(edges)):
            if sum(w > 0 for w in ways) < n - 1:
                continue
            moves = arrows(s, edges, ways)
            # One piece that may go anywhere: all pairs of places are alike.
            for start in range(1 if single else n):
                for goal in range(1, 2) if single else range(n):
                    if goal != start:
                        k = small_kind(n, moves, start, goal)
                        if k:
                            tried += 1
                            if k[0] not in found or k[1] > found[k[0]][1] and found[k[0]][0] == n:
                                found[k[0]] = n, k[1], s, moves, start, goal
    return tried


def sample_board(rnd, n):
    k = rnd.choice((1, 2, 2, 3, 3))
    size = rnd.choice((2, 3, 3, 4))
    s = [(0,) * k]
    while len(s) < n:
        p = rnd.choice(s)
        i = rnd.randrange(k)
        q = p[:i] + (rnd.randrange(size if k > 1 else n),) + p[i + 1:]
        if q not in s:
            s.append(q)
        elif size ** k < n:
            size += 1
    return tuple(s)


def draw(seconds, found, wanted, seed=1, most=9):
    """Random piece puzzles, smallest sizes first."""
    rnd, clock, tried = random.Random(seed), time.time(), 0
    sizes = list(range(6, most + 1))
    for turn, n in enumerate(sizes):
        stop = clock + seconds * (turn + 1) / len(sizes)
        while time.time() < stop:
            s = sample_board(rnd, n)
            edges = links(s)
            one_way = rnd.choice((0, .1, .3, .6, 1))
            gaps = rnd.choice((0, 0, .2, .5))
            ways = [0 if rnd.random() < gaps else rnd.choice((1, 2)) if rnd.random() < one_way else 3 for _ in edges]
            moves = arrows(s, edges, ways)
            start, goal = rnd.sample(range(n), 2)
            k = small_kind(n, moves, start, goal)
            tried += 1
            if k and k[0] in wanted and (k[0] not in found or found[k[0]][0] == n and k[1] > found[k[0]][1]):
                found[k[0]] = n, k[1], s, moves, start, goal
    return tried


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    here = os.path.dirname(os.path.abspath(__file__))
    ap.add_argument("--table", default=os.path.join(here, "raw_types.csv"))
    ap.add_argument("--search", type=float, metavar="SECONDS")
    args = ap.parse_args()
    with open(args.table, encoding="utf-8") as h:
        rows = list(csv.DictReader(h))
    real = defaultdict(list)
    for f in rows:
        real[kind(f)].append(f["name"])
    print(f"{len(rows)} puzzles occupy {len(real)} of {len(all_kinds())} possible kinds\n")
    for k, v in sorted(real.items(), key=lambda x: -len(x[1])):
        print(f"{len(v):3}  {words(k)}\n       {', '.join(v[:4])}")
    # How many kinds would be occupied if the features had nothing to do with each other?
    rnd, columns, counts = random.Random(1), list(zip(*[kind(f) for f in rows])), []
    for _ in range(2000):
        counts.append(len(set(zip(*[rnd.sample(c, len(c)) for c in columns]))))
    print(f"\nshuffled features occupy {sum(counts) / len(counts):.1f} kinds on average, {min(counts)} to {max(counts)}")
    holes = [k for k in all_kinds() if k not in real]
    print(f"\n{len(holes)} holes")
    found = {}
    if args.search is not None:
        for n in (2, 3, 4, 5):
            print(f"{exhaust(n, found)} puzzles with {n} positions tried, all there are")
        print(f"{draw(args.search, found, set(holes))} larger ones drawn at random")
    for k in holes:
        print("-", words(k))
        if k in found:
            n, length, s, moves, start, goal = found[k]
            at = ["".join(map(str, p)) for p in s]
            print(f"    {n} positions, {length} moves, from {at[start]} to {at[goal]}: " +
                  " ".join(f"{at[a]}>{at[b]}" for a, b, _, _ in moves))


if __name__ == "__main__":
    main()

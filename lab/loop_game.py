"""Last Domino. Card moves erase laps of the missing triangle 023.

python -B lab/loop_game.py 3 --show
python -B lab/loop_game.py both --laps 1
python -B lab/loop_game.py 4 --depth 5 --laps 1
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise
from typing import NamedTuple

if __package__:
    from .turn_orders import settings, supports
else:
    from turn_orders import settings, supports


LAP = (0, 2, 3, 0)
AREA = {3: 19, 4: 28}

# Full witnesses. Every adjacent pair is a single local edit, including the
# final free spur. The verifier checks the actual support inequalities.
WITNESS = {
    3: """0230230230 02130230230 0210230230 02102130230 0210210230
          02102102730 0210210730 02102104730 0210210430 021021430
          02102430 021024360 02102460 021024560 02102560
          0210560 021560 02160 0260 020 0""",
    4: """0230230230230 02130230230230 0210230230230 02102302302730
          0210230230730 02102302301730 0210230231730 02102302316730
          0210230231630 021023023160 0210230231460 021023023140
          02102302340 021023023540 0210230237540 021023027540
          02102307540 0210230540 02102306540 0210236540 02102376540
          0210276540 021076540 02176540 0216540 021540 02540 0240 020 0""",
}


def laps(n):
    if n < 0:
        raise ValueError("use a nonnegative lap count")
    return (0,)+LAP[1:]*n


def deck(order):
    if order not in AREA:
        raise ValueError("choose 3 or 4")
    return {s for s in supports(settings(order == 3, order == 4)) if len(s) == 3}


def strip(order):
    return tuple(tuple(map(int, word)) for word in WITNESS[order].split())


def boundary_solution(triangles):
    """Solve boundary * x = one marked lap over Q. Intended for a small deck."""
    faces = sorted(triangles)
    edges = sorted({e for f in faces for e in combinations(f, 2)})
    rows = {e: [Fraction(0)]*(len(faces)+1) for e in edges}
    for i, (a, b, c) in enumerate(faces+[LAP[:3]]):
        rows[a, b][i] = rows[b, c][i] = Fraction(1)
        rows[a, c][i] = Fraction(-1)
    matrix = list(rows.values())
    for j in range(len(faces)):
        pivot = next((i for i in range(j, len(edges)) if matrix[i][j]), None)
        if pivot is None:
            raise ValueError("dependent faces")
        matrix[pivot], matrix[j] = matrix[j], matrix[pivot]
        matrix[j] = [x/matrix[j][j] for x in matrix[j]]
        for i, row in enumerate(matrix):
            if i != j and row[j]:
                matrix[i] = [x-row[j]*y for x, y in zip(row, matrix[j])]
    if any(row[-1] for row in matrix[len(faces):]):
        raise ValueError("no rational filling")
    return {f: row[-1] for f, row in zip(faces, matrix)}


class Score(NamedTuple):
    cards: int
    added: int
    peak: int
    uses: Counter


def edit(u, v, triangles):
    """Return the card used, or None on a free out-and-back."""
    if len(u) > len(v):
        u, v = v, u
    if len(v) == len(u)+1:
        for i in range(1, len(v)-1):
            if v[:i]+v[i+1:] == u:
                card = tuple(sorted(v[i-1:i+2]))
                if card in triangles:
                    return card
    if len(v) == len(u)+2:
        for i in range(len(u)):
            if v[i] == v[i+2] and v[:i+1]+v[i+3:] == u:
                return None
    raise ValueError(f"illegal edit {u} to {v}")


def check(triangles, start, states):
    edges = {pair for f in triangles for pair in combinations(f, 2)}
    edges |= {pair[::-1] for pair in edges}
    last, added, peak, uses = None, 0, 0, Counter()
    for v in states:
        if not v or v[0] or v[-1] or any(e not in edges for e in pairwise(v)):
            raise ValueError(f"bad row {v}")
        if last is None:
            if v != start:
                raise ValueError("wrong start")
        else:
            card = edit(last, v, triangles)
            if card:
                uses[card] += 1
            added += max(0, len(v)-len(last))
        peak = max(peak, len(v)-1)
        last = v
    if last != (0,):
        raise ValueError("unfinished row")
    return Score(sum(uses.values()), added, peak, uses)


def quote(k, a, price_a, b, price_b):
    """Minimize two priced absolute values subject to a*u+b*v=k, coprime a,b."""
    if k < 0 or min(a, b) < 1 or min(price_a, price_b) < 0:
        raise ValueError("invalid price problem")
    u = (k*pow(a, -1, b)) % b
    v = (k-a*u)//b
    choices = []
    for t in {-u//b, -u//b+1, v//a, v//a+1}:
        i, j = u+t*b, v-t*a
        choices.append((price_a*abs(i)+price_b*abs(j), i, j))
    return min(choices)


def private(row):
    """Give a second deck private labels except at the shared 023 circuit."""
    return tuple(v if v in LAP else v+8 for v in row)


def sector(boundary, ring, hub, start, end):
    """Slide a nonempty boundary segment to its spoke path in 3 moves per edge."""
    yield boundary[start:end+1]
    root = boundary[start], ring[start], hub
    for j in range(start, end):
        prefix = (boundary[j], ring[j]) if j == start else root+(ring[j],)
        tail = boundary[j+1:end+1]
        yield prefix+tail
        yield prefix+(ring[j+1],)+tail
        yield root+(ring[j+1],)+tail


def double(i):
    """One 27-card disk and a route replacing lap i by two laps of i+1."""
    if i < 0:
        raise ValueError("negative layer")
    p = LAP if i == 0 else (0, 6+2*i, 7+2*i, 0)
    q = (0, 8+2*i, 9+2*i, 0)
    boundary = p+q[-2::-1]*2
    first = 16+10*i
    # Labels of internal disks are negative, distinct from every lap label.
    ring = tuple(-first-j for j in range(9))+(-first,)
    hub = -first-9
    cards = set()
    for j, (x, y) in enumerate(pairwise(boundary)):
        u, v = ring[j], ring[j+1]
        cards.update(tuple(sorted(f)) for f in ((x, y, u), (y, u, v), (u, v, hub)))
    left = tuple(sector(boundary, ring, hub, 0, 3))
    right = tuple(w[::-1] for w in sector(boundary, ring, hub, 3, 9))
    assert left[-1] == right[-1]
    return cards, left+right[-2::-1]


def extension(depth):
    """Return all cards and a factory streaming a single-lap contraction."""
    if depth < 1:
        raise ValueError("positive depth required")
    a, b = 6+2*depth, 7+2*depth
    cards = {(0, a, b)}
    paths = []
    for i in range(depth):
        extra, path = double(i)
        cards.update(extra)
        paths.append(path)
    paths.append(((0, a, b, 0), (0, a, 0), (0,)))

    def route():
        pending = [0]
        yield LAP
        while pending:
            i = pending.pop()
            suffix = tuple(v for j in reversed(pending) for v in paths[j][0][1:])
            for w in paths[i][1:]:
                yield w+suffix
            if i < depth:
                pending.extend((i+1, i+1))

    return cards, route


def combine(k, blocks, reverse_small=False):
    """Grow missing laps by reversing small donors, or insert nested spurs."""
    yield laps(k)
    if reverse_small:
        for d, m, route in blocks:
            for _ in range(-m):
                suffix = laps(k)[1:]
                for w in tuple(route())[-2::-1]:
                    yield w+suffix
                k += d
        blocks = [block for block in blocks if block[1] > 0]
    extra = sum(-d*m for d, m, _ in blocks if m < 0)
    detour = laps(extra)
    for j in range(1, len(detour)):
        yield laps(k)+detour[1:j+1]+detour[:j][::-1]
    lengths = sum(d*abs(m) for d, m, _ in blocks)
    for d, m, route in sorted(blocks, key=lambda block: block[1] < 0):
        for _ in range(abs(m)):
            lengths -= d
            positives = max(0, lengths-extra)
            suffix = laps(positives)[1:]+laps(lengths-positives)[::-1][1:]
            states = iter(route())
            next(states)
            for w in states:
                yield (w if m > 0 else w[::-1])+suffix


def challenge(order, k, depth=0):
    """Cards, optimal price and witness factory. Use 'both' for the private union."""
    if k < 0 or depth < 0 or (order == "both" and depth):
        raise ValueError("use nonnegative laps and depth, extending only one deck")
    d = 3 if order == "both" else order
    cards = deck(d)
    if order == "both":
        b, cost = 4, AREA[4]
        cards.update(tuple(sorted(private(f))) for f in deck(4))

        def other():
            return map(private, strip(4))
    elif depth:
        b, cost = 1, 28*2**depth-27
        more, other = extension(depth)
        cards.update(more)
    else:
        if k % d:
            raise ValueError("the lap count is not a multiple of the order")
        return cards, AREA[d]*(k//d), lambda: combine(k, [(d, k//d, lambda: strip(d))])
    price, u, v = quote(k, d, AREA[d], b, cost)
    blocks = [(d, u, lambda: strip(d)), (b, v, other)]
    return cards, price, lambda: combine(k, blocks, reverse_small=order == "both")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("deck", nargs="?", choices=("3", "4", "both"), default="3")
    parser.add_argument("--laps", type=int)
    parser.add_argument("--depth", type=int, default=0)
    parser.add_argument("--show", action="store_true")
    args = parser.parse_args()
    d = "both" if args.deck == "both" else int(args.deck)
    k = (1 if d == "both" or args.depth else d) if args.laps is None else args.laps
    if k > 1000 or args.depth > 1000:
        parser.error("at most 1000 laps or layers")
    try:
        cards, price, route = challenge(d, k, args.depth)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"{len(cards)} card types, {price} minimum plays")
    if price > 50000 or k > 100:
        print("Formula only, long replay omitted")
        return
    score = check(cards, laps(k), route())
    assert score.cards == price
    print(f"Witness added {score.added} dominoes, peak {score.peak}")
    if args.show:
        print("Cards", *sorted(cards))
        for row in route():
            print(*row)


if __name__ == "__main__":
    main()

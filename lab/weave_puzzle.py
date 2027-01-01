"""One Necklace. Relace one seam at a time while keeping one closed cord.

python -B lab/weave_puzzle.py
python -B lab/weave_puzzle.py --layers 5 --twins
python -B lab/weave_puzzle.py --word 1 2 1 3 2 3 --red 1 --goal 2 3
python -B lab/weave_puzzle.py --word 1 2 1 3 2 3 --terminals 1 3

Seams and script entries are one-based. Bit zero represents seam 1.
"""
import argparse
from collections import Counter
from heapq import heappop, heappush
from typing import NamedTuple


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def bits(labels, n):
    mask = 0
    for a in labels:
        if not 1 <= a <= n:
            raise ValueError("unknown seam")
        mask |= 1 << (a-1)
    return mask


def chain(layers, twins=False):
    """Adjacent groups interlace, members of the same group do not."""
    if layers < 0:
        raise ValueError("negative layer count")
    sizes = [1] + [2 if twins else 1]*layers + [1, 1]
    groups, offset = [], 1
    for size in sizes:
        groups.append(tuple(range(offset, offset+size)))
        offset += size
    word = list(groups[0])
    for prior, current in zip(groups, groups[1:]):
        word.extend(current)
        word.extend(reversed(prior))
    word.extend(reversed(groups[-1]))
    return tuple(word)


def interlace(word, red):
    n = len(word)//2
    if not n or Counter(word) != {j: 2 for j in range(1, n+1)} or not 0 <= red < 1 << n:
        raise ValueError("use each of 1 through n exactly twice, with a valid red mask")
    rows = []
    for i in range(n):
        left, right = [p for p, a in enumerate(word) if a == i+1]
        row = red & (1 << i)
        for a in word[left+1:right]:
            row ^= 1 << (a-1)
        rows.append(row)
    return tuple(rows)


def cord_kit(word, red):
    """End types in clockwise order on each piece after its tag. H hook, E eye."""
    interlace(word, red)
    seen = set()
    joins = []
    for label in word:
        reverse = label in seen and red & (1 << (label-1))
        joins.append("EH" if reverse else "HE")
        seen.add(label)
    return tuple(a[1]+b[0] for a, b in zip(joins, joins[1:]+joins[:1]))


def from_steiner(word, terminals):
    """Wrap one endpoint of every terminal chord with a private pendant."""
    n = len(word)//2
    graph = interlace(word, 0)
    if not 0 < terminals < 1 << n:
        raise ValueError("use a nonempty terminal mask within the supplied diagram")
    full = (1 << n)-1
    if flood(graph, full, 1) != full:
        raise ValueError("the initial interlacement graph must be connected")
    output, goal, pending = [], terminals, terminals
    for a in word:
        bit = 1 << (a-1)
        if pending & bit:
            pending ^= bit
            n += 1
            output.extend((n, a, n))
            goal |= 1 << (n-1)
        else:
            output.append(a)
    return tuple(output), terminals & -terminals, goal


def loops(word, red, changed):
    """Trace actual cord ends without evaluating a matrix. Use a validated word."""
    length = 2*len(word)
    pairing = [i ^ 1 for i in range(length)]
    pending = {}
    for p, a in enumerate(word):
        b = 1 << (a-1)
        if changed & b:
            if a not in pending:
                pending[a] = 2*p
                continue
            first, second = pending.pop(a), 2*p
            for end in (0, 1):
                i = first + end
                j = second + (end if red & b else 1-end)
                pairing[i], pairing[j] = j, i
    seen, count = set(), 0
    for end in range(length):
        if end not in seen:
            count += 1
            i = end
            while i not in seen:
                j = pairing[i]
                seen.update((i, j))
                i = (j + (1 if j % 2 else -1)) % length
    return count


def nullity(rows, mask):
    """Nullity of a principal submatrix over the two-element field."""
    pivots = {}
    for i in indices(mask):
        x = rows[i] & mask
        while x:
            key = x.bit_length()
            if key not in pivots:
                pivots[key] = x
                break
            x ^= pivots[key]
    return mask.bit_count()-len(pivots)


def lit(rows):
    return sum(row & (1 << i) for i, row in enumerate(rows))


def flood(rows, allowed, start):
    reached = todo = start & allowed
    while todo:
        i = (todo & -todo).bit_length()-1
        new = rows[i] & allowed & ~reached
        reached |= new
        todo = (todo ^ (1 << i)) | new
    return reached


def cost(mask, weights):
    return sum(weights[i] for i in indices(mask))


def connect(rows, goal, weights, terminals):
    """Subset DP on target components with a free root adjacent to lit seams."""
    root, seeds = len(rows), lit(rows)
    graph = [row | (((seeds >> i) & 1) << root) for i, row in enumerate(rows)] + [seeds]
    fees = [0 if goal >> i & 1 else c for i, c in enumerate(weights)] + [0]
    table = {}
    for mask in range(1, 1 << len(terminals)):
        queue, found = [], {}
        if mask.bit_count() == 1:
            heappush(queue, (0, terminals[mask.bit_length()-1], 0))
        left = (mask-1) & mask
        while left:
            right = mask ^ left
            if left < right:
                for i, (c, a) in table[left].items():
                    d, b = table[right][i]
                    candidate = (c+d-fees[i], a | b)
                    if i not in found or candidate < found[i]:
                        found[i] = candidate
            left = (left-1) & mask
        for i, (c, a) in found.items():
            heappush(queue, (c, i, a))
        done = {}
        # All representatives reach the root, so each table has the same keys.
        while queue:
            price, i, path = heappop(queue)
            if i in done:
                continue
            done[i] = price, path
            for j in indices(graph[i]):
                if j not in done:
                    # A zero-priced helper is still a physical seam on the path.
                    extra = 1 << j if j != root and not (goal >> j & 1) else 0
                    heappush(queue, (price+fees[j], j, path | extra))
        table[mask] = done
    price, chosen = table[(1 << len(terminals))-1][root]
    assert price == cost(chosen, weights)
    return chosen


def cheapest_helpers(rows, goal, weights):
    """Choose between terminal subsets and direct enumeration of spare seams."""
    n, seeds = len(rows), lit(rows)
    full = (1 << n)-1
    if flood(rows, full, seeds) & goal != goal:
        return None
    unserved = goal ^ flood(rows, goal, seeds)
    if not unserved:
        return 0
    terminals = []
    while unserved:
        first = unserved & -unserved
        terminals.append(first.bit_length()-1)
        unserved ^= flood(rows, goal, first)
    options = full ^ goal
    t = len(terminals)
    if t == 1 or (2*t <= options.bit_count() and (n+1) * (1 << t) <= 200_000):
        return connect(rows, goal, weights, terminals)
    helpers = options
    best = None
    while helpers:
        candidate = cost(helpers, weights), helpers
        chosen = goal | helpers
        if (best is None or candidate < best) and flood(rows, chosen, seeds) == chosen:
            best = candidate
        helpers = (helpers-1) & options
    return best[1]


def lift(rows, goal, helpers):
    """Turn a supported target and helper set into a shortest script on that set."""
    active = goal | helpers
    if goal & helpers or nullity(rows, goal) or flood(rows, active, lit(rows)) != active:
        raise ValueError("singular goal, overlapping sets or component without a red seam")
    work = list(rows)
    moves = []
    while active:
        live = lit(work) & active
        if live & helpers:
            i = next(indices(live & helpers))
            helpers ^= 1 << i
        else:
            i = max(indices(live), key=lambda j: (live ^ (work[j] & active)).bit_count())
            active ^= 1 << i
        moves.append(i+1)
        neighbours = work[i] & active & ~(1 << i)
        for j in indices(neighbours):
            work[j] ^= neighbours
    return tuple(moves)


class Plan(NamedTuple):
    price: int
    helpers: int
    moves: tuple[int, ...]


def solve(rows, goal, weights=None):
    n = len(rows)
    if not 0 <= goal < 1 << n or any(not 0 <= x < 1 << n for x in rows):
        raise ValueError("mask out of range")
    if any(not rows[j] >> i & 1 for i, row in enumerate(rows) for j in indices(row)):
        raise ValueError("the matrix must be symmetric")
    if weights is None:
        weights = (1,)*n
    if len(weights) != n or any(type(c) is not int or c < 0 for c in weights):
        raise ValueError("one nonnegative integer charge per seam required")
    if nullity(rows, goal):
        return None
    helpers = cheapest_helpers(rows, goal, weights)
    if helpers is None:
        return None
    script = lift(rows, goal, helpers)
    return Plan(sum(weights[i-1] for i in script), helpers, script)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--layers", type=int, default=3)
    p.add_argument("--twins", action="store_true")
    p.add_argument("--word", type=int, nargs="+")
    p.add_argument("--red", type=int, nargs="*", help="initially reversing seams (default 1)")
    p.add_argument("--goal", type=int, nargs="+")
    p.add_argument("--weights", type=int, nargs="+", help="nonnegative integer charges")
    p.add_argument("--terminals", type=int, nargs="+",
                   help="compile the diagram and terminal labels as a unit-price Steiner instance")
    p.add_argument("--kit", action="store_true", help="show clockwise end types for each cord")
    args = p.parse_args()
    try:
        word = tuple(args.word) if args.word else chain(args.layers, args.twins)
        n = len(word)//2
        if args.terminals:
            if args.red is not None or args.goal or args.weights:
                p.error("--terminals supplies the red seam, goal and unit charges")
            word, red, goal = from_steiner(word, bits(args.terminals, n))
        else:
            red = bits([1] if args.red is None else args.red, n)
            goal = bits(args.goal or [n-1, n], n)
        rows = interlace(word, red)
        plan = solve(rows, goal, args.weights)
    except ValueError as e:
        p.error(str(e))
    print("Lace around the starting loop", *word)
    if args.kit:
        print("Cord ends after each tag (H hook, E eye)", *cord_kit(word, red))
    print("Red seams", *(i+1 for i in indices(red)))
    print("Relace", *(i+1 for i in indices(goal)))
    if plan is None:
        print("Target splits the necklace" if loops(word, red, goal) > 1
              else "Target is one necklace but unreachable")
        return
    print("Moves", *plan.moves)
    if args.terminals:
        print("Minimum Steiner set", *(i+1 for i in indices(plan.helpers)))
    state = 0
    for seam in plan.moves:
        state ^= 1 << (seam-1)
        assert loops(word, red, state) == 1
    assert state == goal
    print(f"Minimum price {plan.price}. All intermediate lacings form one necklace.")


if __name__ == "__main__":
    main()

"""The damaged tilt card. One planar bead, two turn choices and noisy pad observations."""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from itertools import product
import json

if __package__:
    from .tilt_board import CODES, tray
else:
    from tilt_board import CODES, tray


def odd_bound(h):
    """Sharp odd path count with h excess vertices in a simple layered graph."""
    if h < 0:
        raise ValueError("Negative allowance")
    if h < 2:
        return 1
    return 5*3**((h-3)//2) if h % 2 else 3**(h//2)


def bounds(states, length, errors):
    """Upper bounds on shortest wins, tight for length >= errors*h + 1."""
    if length < 1 or errors < 1 or states < length+1:
        raise ValueError("Use positive length, positive errors and at least length+1 pads")
    h = (states-length-1)//errors
    return 2**h, odd_bound(h)


@dataclass(frozen=True)
class Puzzle:
    table: tuple
    layers: tuple
    count: int
    errors: int

    @property
    def length(self):
        return len(self.layers)-1


def build(h=3, errors=2, *, odd=True, length=None):
    """Construct the optimal odd-count tray, or all 2**h choices if odd is false."""
    if h < 0 or errors < 1:
        raise ValueError("Use nonnegative h and positive errors")
    q = errors
    d = q*h+1 if length is None else length
    if d < q*h+1:
        raise ValueError("This construction requires length >= errors*h+1")
    if odd and h == 1:
        h = 0
    count = odd_bound(h) if odd else 2**h
    # For an odd count use independent pairs and, when necessary, one triple.
    restrictions = set()
    if odd:
        groups = [3]*int(h % 2) + [2]*((h-3*(h % 2))//2)
        start = 0
        for width in groups:
            restrictions.update(range(start+1, start+width))
            start += width

    layers = [(0,)] + [(2*i-1, 2*i) for i in range(1, q*h+1)]
    layers.extend((i+q*h,) for i in range(q*h+1, d+1))
    size = layers[-1][0]+1
    table = [[None]*size for _ in range(2)]
    for step in range(d):
        for prev, src in enumerate(layers[step]):
            for nxt, dst in enumerate(layers[step+1]):
                if step < q*h and step % q == 0:
                    if prev == nxt == 1 and step//q in restrictions:
                        continue
                    bit = prev ^ nxt
                else:
                    if step < q*h and prev != nxt:
                        continue
                    bit = prev
                table[bit][src] = dst
    # Partial injections become permutations. Fill the holes in increasing order.
    for row in table:
        unused = set(range(size)).difference(row)
        missing = [i for i, j in enumerate(row) if j is None]
        if len(unused) != len(missing):
            raise ArithmeticError("A turn was not injective")
        for source, target in zip(missing, sorted(unused)):
            row[source] = target
    return Puzzle(tuple(map(tuple, table)), tuple(layers), count, errors)


def replay(puzzle, bits):
    position = 0
    pads = []
    for bit in bits:
        position = puzzle.table[int(bit)][position]
        pads.append(position)
    return tuple(pads)


def repair(puzzle, bits, pads):
    """Nearest minimum-length card. Use ? for an erased bit and None for an erased pad."""
    if len(bits) != puzzle.length or len(pads) != puzzle.length-1 or set(bits)-set("01?"):
        raise ValueError("Need d characters in 01? and d-1 pad reports")
    current = {0: (0, 1)}
    parent = {}
    for i, layer in enumerate(puzzle.layers[1:]):
        following = {}
        for src, (old, ways) in current.items():
            for bit, row in enumerate(puzzle.table):
                dst = row[src]
                if dst not in layer:
                    continue
                cost = old + (bits[i] not in ("?", str(bit)))
                if i < len(pads) and pads[i] is not None:
                    cost += pads[i] != dst
                if dst not in following or cost < following[dst][0]:
                    following[dst] = cost, ways
                    parent[dst] = src, str(bit)
                elif cost == following[dst][0]:
                    following[dst] = cost, ways+following[dst][1]
        current = following
    goal = puzzle.layers[-1][0]
    cost, ways = current[goal]
    reverse = []
    while goal:
        goal, bit = parent[goal]
        reverse.append(bit)
    word = "".join(reversed(reverse))
    return dict(changes=cost, nearest=ways, turns=word, pads=replay(puzzle, word)[:-1],
                tilts="".join(CODES[int(b)] for b in word))

def completions(row, depth):
    """All per-letter permutations preserving the live forward arcs exactly."""
    row = list(row)
    sources = [i for i, j in enumerate(row) if depth[j] <= depth[i]]
    available = {row[i] for i in sources}

    def visit(k):
        if k == len(sources):
            yield tuple(row)
            return
        u = sources[k]
        for v in sorted(available):
            if depth[v] <= depth[u]:
                row[u] = v
                available.remove(v)
                yield from visit(k+1)
                available.add(v)

    yield from visit(0)


def example():
    """Tune the example for actual one-turn mistakes, retaining its five shortest walks."""
    base = build()
    depth = {v: i for i, layer in enumerate(base.layers) for v in layer}
    events = []
    for bits in product((0, 1), repeat=base.length):
        if replay(base, bits)[-1] == base.layers[-1][0]:
            for i, b in enumerate(bits):
                events.append(bits[:i]+(1-b,)+bits[i+1:])
    histogram = Counter()
    winner = None
    for table in product(*(completions(row, depth) for row in base.table)):
        candidate = Puzzle(table, base.layers, base.count, base.errors)
        costs = [base.length-depth[replay(candidate, bits)[-1]] for bits in events]
        histogram[max(costs)] += 1
        key = max(costs), sum(costs), table
        if winner is None or key < winner:
            winner, game, distribution = key, candidate, Counter(costs)
    return game, dict(worst_cases=histogram, recovery=distribution, total=winner[1])

def all_labelings():
    """Exhaust the 14-pad, seven-step, five-word permutation class at bit distance 3."""
    base = build()
    depth = {v: i for i, layer in enumerate(base.layers) for v in layer}
    wins = [s for s in product((0, 1), repeat=7) if replay(base, s)[-1] == 13]
    hist = Counter()
    best = None
    # Fix the first labeling by a global swap. Complement each later layer freely.
    for tail in product((0, 1), repeat=6):
        mask = (0,)+tail+(0,)
        table = [[base.table[b ^ mask[depth[i]]][i] for i in range(14)] for b in (0, 1)]
        for row in table:
            free = [i for i, j in enumerate(row) if depth[j] <= depth[i]]
            unused = set(range(14))-{j for i, j in enumerate(row) if depth[j] > depth[i]}
            for i, j in zip(free, sorted(unused)):
                row[i] = j
        slips = []
        for bits in wins:
            s = tuple(x ^ y for x, y in zip(bits, mask))
            for i, b in enumerate(s):
                slips.append(s[:i]+(1-b,)+s[i+1:])
        for pair in product(*(completions(row, depth) for row in table)):
            costs = []
            for word in slips:
                position = 0
                for bit in word:
                    position = pair[bit][position]
                costs.append(7-depth[position])
            key = max(costs), sum(costs)
            hist[key[0]] += 1
            if best is None or key < best:
                best = key
    return hist, best


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--h", type=int, default=3)
    parser.add_argument("--errors", type=int, default=2)
    parser.add_argument("--length", type=int)
    parser.add_argument("--all", action="store_true", help="Use the full count instead of the odd maximum")
    parser.add_argument("--audit", action="store_true", help="Audit the complete five-word class")
    parser.add_argument("--table", action="store_true")
    parser.add_argument("--turns")
    parser.add_argument("--pads", nargs="*", help="Recorded intermediate pad numbers or ?")
    args = parser.parse_args()
    game = build(args.h, args.errors, odd=not args.all, length=args.length)
    tuned = args.h == 3 and args.errors == 2 and not args.all and game.length == 7
    if tuned:
        game, stats = example()
    result = dict(pads=len(game.table[0]), length=game.length,
                  shortest=game.count, errors=game.errors, cells=len(tray(*game.table)))
    if tuned:
        result["tuning"] = stats
    if args.audit:
        result["five_word_audit"] = all_labelings()
    if args.table:
        result["permutations"] = game.table
    if args.turns is not None or args.pads is not None:
        bits = args.turns if args.turns is not None else "?"*game.length
        pads = ([None if p == "?" else int(p) for p in args.pads] if args.pads is not None
                else [None]*(game.length-1))
        result["repair"] = repair(game, bits, pads)
    print(json.dumps(result))

"""Find small puzzles about how many routes can pass a shared station.

See research/observation/memory_search.md. The default output gives the card puzzle
without its solution. All searches run in memory.
"""

import argparse
from collections import Counter
from itertools import combinations, product
import json
from math import comb
from string import ascii_uppercase
import sys


def label(mask):
    return "".join(c for i, c in enumerate(ascii_uppercase) if mask >> i & 1)


def spots(mask):
    return [f"{'LMR'[j%3]}{j//3+1}" for j in range(9) if mask >> j & 1]


def flip(card):
    return ((card & 0b001001001) << 2) | (card & 0b010010010) | ((card & 0b100100100) >> 2)


def decks():
    """All 3x3 decks, fixing the axis rows on singleton cards A, B and C."""
    # Each card has one middle hole, and never both sides of the same row.
    # Its middle hole must be a label actually present on that card.
    sides = [sum(x << (3*i) for i, x in enumerate(row))
             for row in product((0, 1, 4), repeat=3)]
    domains = {s: [side | (2 << (3*i)) for i in range(3) if s >> i & 1 for side in sides]
               for s in range(1, 8)}
    reflected = [flip(x) for x in range(512)]
    order = (1, 2, 4, 3, 5, 6, 7)
    chosen = {}

    def assign():
        if len(chosen) == 7:
            yield (0,) + tuple(chosen[i] for i in range(1, 8))
            return
        s = order[len(chosen)]
        for card in domains[s]:
            image = reflected[card]
            if all((image & other).bit_count() == int(bool(s & t))
                   for t, other in chosen.items()):
                chosen[s] = card
                yield from assign()
                del chosen[s]

    yield from assign()


def punches(deck):
    return sum(x.bit_count() for x in deck)


def structural_key(deck):
    """Ignore permutations and left/right reversals of the off-axis pairs."""
    columns = [tuple(i for i, card in enumerate(deck) if card >> j & 1) for j in range(9)]
    return tuple(columns[1::3]), tuple(sorted(tuple(sorted((columns[i], columns[i+2])))
                                              for i in (0, 3, 6)))


def discover(solutions):
    """Smallest number of completely supplied cards forcing a unique completion."""
    for size in range(1, 8):
        puzzles = []
        for ids in combinations(range(1, 8), size):
            seen = {}
            for deck in solutions:
                clues = tuple(deck[i] for i in ids)
                seen[clues] = None if clues in seen else deck
            for clues, deck in seen.items():
                if deck:
                    puzzles.append((punches(deck), punches(clues), ids, clues, deck))
        if puzzles:
            return sorted(puzzles)
    raise AssertionError("No deck found")


def conflict(deck):
    """First failed comparison, computed by reflecting coordinate sets."""
    coords = [{(r, c) for r, c in product(range(3), repeat=2) if x >> (3*r+c) & 1}
              for x in deck]
    for s, holes in enumerate(coords):
        image = {(r, 2-c) for r, c in holes}
        for t, other in enumerate(coords):
            matches = image & other
            if len(matches) != int(bool(s & t)):
                return dict(top=label(s), bottom=label(t), expected=int(bool(s & t)),
                            observed=spots(sum(1 << (3*r+c) for r, c in matches)))
    return None


def check_submission(cards, fixed):
    if isinstance(cards, dict) and "solution" in cards:
        cards = cards["solution"]
    if not isinstance(cards, dict) or set(cards) != {label(s) for s in range(1, 8)}:
        raise ValueError("List the holes for all seven cards.")
    deck = [0]
    for s in range(1, 8):
        holes = cards[label(s)]
        if not isinstance(holes, list) or any(p not in spots(511) for p in holes):
            raise ValueError("Use lists of positions L1 through R3.")
        if len(set(holes)) != len(holes):
            raise ValueError("List each position at most once per card.")
        card = sum(1 << spots(511).index(p) for p in holes)
        if s in fixed and card != fixed[s]:
            return dict(valid=False, problem=f"Keep the given card {label(s)}.")
        if s in (1, 2, 4) and not card & (2 << (3*(s.bit_length()-1))):
            return dict(valid=False, problem=f"Keep the middle hole on {label(s)}.")
        deck.append(card)
    test = conflict(deck)
    return dict(valid=test is None, mismatch=test, punches=punches(deck))


def reflected_ports(k):
    """Return axis positions and opposite pairs as lists of card labels."""
    cards = range(1, 1 << k)
    axis = [[label(s) for s in cards if (s & -s) == 1 << i] for i in range(k)]
    pairs = [([label(a) for a in cards if (a & -a) < (b & -b) and a & b], [label(b)])
             for b in cards if not b & 1]
    return {"axis": axis, "side_pairs": pairs}


def double_light(k):
    """One deck with at most two lights. M and N are fixed, B swaps with b, etc."""
    if k == 3:
        cards = dict(A="M", B="N", C="Cc", AB="MN", AC="MC", BC="Nc", ABC="MNC")
    elif k == 4:
        cards = dict(A="M", B="Bb", C="Cc", D="Dd", AB="MB", AC="MC", AD="MD",
                     BC="Bbc", CD="Ccd", BD="Ddb", ABC="MBC", ABD="MBD", ACD="MCD",
                     BCD="Bbcd", ABCD="MBcD")
    else:
        raise ValueError("Two-light examples use three or four labels.")
    fixed = "MN" if k == 3 else "M"
    side_pairs = ["Cc"] if k == 3 else ["Bb", "Cc", "Dd"]
    if set(cards) != {label(i) for i in range(1, 1 << k)}:
        raise AssertionError("Missing card")
    for a, b in product(cards, repeat=2):
        image = {x if x in fixed else x.swapcase() for x in cards[a]}
        if not image <= set(fixed + "".join(side_pairs)):
            raise AssertionError("Undeclared port")
        lights = len(image.intersection(cards[b]))
        if lights > 2 or bool(lights) != bool(set(a).intersection(b)):
            raise AssertionError("Invalid two-light deck")
    return dict(axis=fixed, side_pairs=side_pairs, cards=cards)


def blocks(k, cap):
    """Build one possible station per nonempty local entry set in each block."""
    quotient, extra = divmod(k, cap)
    start = 0
    ports = []
    for i in range(cap):
        width = quotient + int(i < extra)
        block = ((1 << width) - 1) << start
        for mask in range(1, 1 << width):
            ports.append((block, mask << start))
        start += width
    return ports


def bounds(k):
    """Full overlap board. Report a gap rather than asserting an optimum there."""
    n = (1 << k) - 1
    rows = []
    for cap in range(1, k+1):
        q, r = divmod(k, cap)
        upper = (cap-r)*((1 << q)-1) + r*((1 << (q+1))-1)
        low, high = 2*k-cap, upper
        while low < high:
            mid = (low + high) // 2
            if sum(comb(mid, i) for i in range(1, cap+1)) >= n:
                high = mid
            else:
                low = mid + 1
        rows.append(dict(cap=cap, lower=low, upper=upper))
    return dict(labels=k, deterministic=n, mirrored_exact=n+k-1, station_bounds=rows)


def verify_ports(k):
    """Replay all entry and exit pairs, including self comparisons."""
    cards = range(1, 1 << k)
    masks = reflected_ports(k)
    routes = [(row, row) for row in masks["axis"]]
    for u, v in masks["side_pairs"]:
        routes.extend([(u, v), (v, u)])
    counts = Counter((a, b) for u, v in routes for a in u for b in v)
    if len(routes) != (1 << k) + k - 2:
        raise AssertionError("Wrong number of mirrored ports")
    for a, b in product(cards, repeat=2):
        if counts[label(a), label(b)] != int(bool(a & b)):
            raise AssertionError("Incorrect reflected construction")
    for row in bounds(k)["station_bounds"]:
        cap = row["cap"]
        ports = blocks(k, cap)
        if len(ports) != row["upper"] or row["lower"] > row["upper"]:
            raise AssertionError("Inconsistent route bounds")
        if (cap == 1 or 2*cap >= k) and row["lower"] != row["upper"]:
            raise AssertionError("Expected a tight cap")
        for a, b in product(cards, repeat=2):
            n = sum((a & group) == chosen and bool(b & chosen) for group, chosen in ports)
            if bool(n) != bool(a & b) or n > cap:
                raise AssertionError("Incorrect block construction")


def restricted_exits():
    """Check the four-letter example with exits of size one or two."""
    exits = [b for b in range(1, 16) if b.bit_count() <= 2]
    rows = {sum(1 << i for i, b in enumerate(exits) if a & b) for a in range(1, 16)}
    # Independence modulo two gives a lower bound on real rank for this 0/1 matrix.
    basis = {}
    for x in rows:
        while x:
            pivot = x.bit_length()
            if pivot not in basis:
                basis[pivot] = x
                break
            x ^= basis[pivot]
    if len(rows) != 15 or len(basis) != len(exits) or len(exits) != 10:
        raise AssertionError("Restricted exit count mismatch")
    return dict(distinct_rows=len(rows), independent_columns=len(basis))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", default="puzzle",
                        choices=("puzzle", "solve", "check", "census", "bounds", "mirror",
                                 "double", "blocks", "verify"))
    parser.add_argument("--labels", type=int, default=3, help="alphabet size for bounds or layouts")
    parser.add_argument("--cap", type=int, default=2, help="maximum passage count for blocks")
    parser.add_argument("--rank", type=int, default=0, help="zero-based puzzle index")
    args = parser.parse_args()
    k = args.labels
    if args.mode == "bounds":
        if k < 1:
            parser.error("Choose a positive number of labels.")
        result = bounds(k)
    elif args.mode == "double":
        try:
            result = double_light(k)
        except ValueError as exc:
            parser.error(str(exc))
    elif args.mode in ("mirror", "blocks"):
        if not 1 <= k <= 8:
            parser.error("Explicit layouts cover 1 to 8 labels. Use bounds for larger alphabets.")
        if args.mode == "mirror":
            result = reflected_ports(k)
        else:
            if not 1 <= args.cap <= k:
                parser.error("Choose a cap from 1 through the number of labels.")
            result = [dict(block=label(group), entry=label(chosen)) for group, chosen in blocks(k, args.cap)]
    else:
        if k != 3:
            parser.error("The card search is for the 3 by 3 puzzle.")
        solutions = list(decks())
        puzzles = discover(solutions)
        if args.mode in ("census", "verify"):
            reps = {structural_key(deck): punches(deck) for deck in solutions}
            result = dict(decks=len(solutions), structures=len(reps),
                          structures_by_punches=dict(sorted(Counter(reps.values()).items())),
                          clues=len(puzzles[0][2]), puzzles=len(puzzles))
            if args.mode == "verify":
                for deck in solutions:
                    if conflict(deck):
                        raise AssertionError("Incorrect light count")
                for n in range(1, 7):
                    verify_ports(n)
                for n in (3, 4):
                    double_light(n)
                if (len(solutions), len(reps), len(puzzles)) != (2592, 54, 2016):
                    raise AssertionError("Census mismatch")
                result["verified_labels"] = [1, 2, 3, 4, 5, 6]
                result["restricted_exits"] = restricted_exits()
        else:
            if not 0 <= args.rank < len(puzzles):
                parser.error(f"Choose rank 0 through {len(puzzles)-1}.")
            _, _, ids, clues, deck = puzzles[args.rank]
            result = dict(singleton_centers={"A": "M1", "B": "M2", "C": "M3"},
                          given={label(i): spots(x) for i, x in zip(ids, clues)})
            if args.mode == "solve":
                result["solution"] = {label(i): spots(deck[i]) for i in range(1, 8)}
                result["punches"] = punches(deck)
            elif args.mode == "check":
                try:
                    result = check_submission(json.load(sys.stdin), dict(zip(ids, clues)))
                except ValueError as exc:
                    parser.error(str(exc))
    print(json.dumps(result))


if __name__ == "__main__":
    main()

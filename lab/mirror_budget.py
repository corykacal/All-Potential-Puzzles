"""Afterglow. Synthesize perforated cards with prescribed pulses during a slide.

Run py -3 -B lab/mirror_budget.py --help. See research/observation/mirror_budget.md.
"""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import accumulate, combinations, product
import json
import sys

if __package__:
    from . import memory_search as mirror
else:
    import memory_search as mirror


LABELS = tuple(mirror.label(i) for i in range(1, 8))
CLUE = 0b000001011  # ABC has L1, M1 and L2
DELAYED = (0, 0, 0, 1, 0)


def scan(a, b, radius=1):
    """Reflect the upper card, then move it from first to last registration."""
    return tuple(sum((r, d-x) in b for r, x in a) for d in range(4*radius + 1))


def coords(mask):
    return frozenset(divmod(i, 3) for i in range(9) if mask >> i & 1)


def census():
    """Filter the seven-card catalog by time, then by the supplied ABC card."""
    counts = Counter()
    answers = []
    tests = [(i, j) for i, j in combinations(range(1, 8), 2) if not i & j]
    for deck in mirror.decks():
        counts["center"] += 1
        cards = [coords(m) for m in deck]
        scans = [scan(cards[i], cards[j]) for i, j in tests]
        if all(not any(t[:3]) for t in scans):
            counts["no_early"] += 1
            if all(any(t) for t in scans):
                counts["eventually"] += 1
            if all(t == DELAYED for t in scans):
                counts["exact"] += 1
                if deck[7] == CLUE:
                    answers.append(deck)
    if len(answers) != 1:
        raise AssertionError("The supplied card should force exactly one completion")
    return dict(counts), answers[0]


def solve():
    counts, deck = census()
    cards = {mirror.label(i): coords(deck[i]) for i in range(1, 8)}
    first = Counter()
    for x, y in combinations(LABELS, 2):
        pulses = scan(cards[x], cards[y])
        first[next(i for i, n in enumerate(pulses) if n)] += 1
    return dict(census=counts, cards={mirror.label(i): mirror.spots(deck[i]) for i in range(1, 8)},
                first_lights=[first[i] for i in range(5)])


def play(pair):
    cards = solve()["cards"]
    holes = [coords(sum(1 << mirror.spots(511).index(p) for p in cards[x])) for x in pair]
    lights = scan(*holes)
    return dict(pair=pair, lights=lights, pin_budgets=[1, 2, 3, 4, 5],
                components=list(accumulate(lights)))


def identify():
    """Minimax travel to identify a hidden card, stopping on the first light."""
    cards = solve()["cards"]
    holes = {x: coords(sum(1 << mirror.spots(511).index(p) for p in cards[x])) for x in cards}
    first = {(x, y): next(i for i, n in enumerate(scan(holes[x], holes[y])) if n)
             for x, y in product(cards, repeat=2)}

    def report(x, y, cap):
        return first[x, y] if first[x, y] <= cap else None

    @lru_cache(None)
    def travel(possible, scans):
        if len(possible) == 1:
            return 0
        ans = float("inf")
        if scans:
            for x, cap in product(cards, range(4)):
                groups = defaultdict(list)
                for y in possible:
                    groups[report(x, y, cap)].append(y)
                if len(groups) > 1:
                    ans = min(ans, max((cap if r is None else r) + travel(tuple(g), scans-1)
                                       for r, g in groups.items()))
        return ans

    plans = []
    for probes in ((("AB", 2), ("BC", 1)), (("AB", 2), ("AC", 0), ("BC", 0))):
        table = {y: tuple(report(x, y, cap) for x, cap in probes) for y in cards}
        cost = travel(tuple(cards), len(probes))
        if len(set(table.values())) != len(cards) or cost != sum(c for _, c in probes):
            raise AssertionError("Probe plan is not optimal")
        plans.append(dict(probes=probes, records=table, travel=cost))
    return plans


def check(cards):
    """Return a concrete failed pair for a proposed Afterglow deck."""
    if isinstance(cards, dict) and "cards" in cards:
        cards = cards["cards"]
    positions = mirror.spots(511)
    if not isinstance(cards, dict) or set(cards) != set(LABELS):
        raise ValueError("Supply the seven labels as keys and hole lists as values.")
    deck = [0]
    for name in LABELS:
        row = cards[name]
        if (not isinstance(row, list) or any(s not in positions for s in row)
                or len(set(row)) != len(row)):
            raise ValueError(f"Bad holes on {name}.")
        deck.append(sum(1 << positions.index(s) for s in row))
    if deck[7] != CLUE or any(f"M{i}" not in cards[x] for i, x in enumerate("ABC", 1)):
        return dict(valid=False, problem="Keep the ABC card and singleton center holes.")
    failed = mirror.conflict(deck)
    if failed:
        return dict(valid=False, center=failed)
    for i, j in combinations(range(1, 8), 2):
        if not i & j:
            times = scan(coords(deck[i]), coords(deck[j]))
            if times != DELAYED:
                return dict(valid=False, pair=[mirror.label(i), mirror.label(j)], lights=times)
    return dict(valid=True)


def orient(cards, late):
    """Point trees at a highest-degree root. Direct each unique cycle coherently."""
    adj = {x: set() for x in cards}
    for u, v in late:
        adj[u].add(v)
        adj[v].add(u)
    parent = {}
    for start in cards:
        if start in parent:
            continue
        comp, todo = {start}, [start]
        for x in todo:
            for y in sorted(adj[x] - comp):
                comp.add(y)
                todo.append(y)
        e = sum(len(adj[x]) for x in comp) // 2
        if e > len(comp):
            return None, sorted(comp)
        if e < len(comp):
            root = min(comp, key=lambda x: (-len(adj[x]), x))
            parent[root] = None
            queue = [root]
            for x in queue:
                for y in sorted(adj[x]):
                    if y not in parent:
                        parent[y] = x
                        queue.append(y)
        else:
            # Peel leaves, then traverse the remaining cycle in a fixed direction.
            leaves = sorted(x for x in comp if len(adj[x]) == 1)
            for x in leaves:
                y = next(iter(adj[x]))
                parent[x] = y
                adj[y].remove(x)
                if len(adj[y]) == 1:
                    leaves.append(y)
            x = min(comp - parent.keys())
            prev = None
            while x not in parent:
                parent[x] = min(adj[x] - {prev})
                prev, x = x, parent[x]
    return parent, None


def audit(cards, rows, radius, requests):
    """Reproject the actual masks. A missing request means a dark distinct pair."""
    holes = {x: set() for x in cards}
    for i, row in enumerate(rows):
        if len(row) != 2*radius+1:
            raise AssertionError("Wrong card width")
        for j, names in enumerate(row):
            for x in names:
                holes[x].add((i, j))
    for x in cards:
        if scan(holes[x], holes[x], radius)[2*radius] != 1:
            raise AssertionError(f"Bad self-test on {x}")
    for x, y in combinations(cards, 2):
        actual = scan(holes[x], holes[y], radius)
        wanted = Counter(requests.get((x, y), []))
        if any(n != wanted[d] for d, n in enumerate(actual)):
            raise AssertionError(f"Bad pulse schedule on {x}, {y}")


def thin(cards, late):
    """Exactly one light per distinct pair over the entire three-column sweep."""
    parent, bad = orient(cards, late)
    if bad is not None:
        return dict(feasible=False, crowded_component=bad)
    groups = defaultdict(list)
    for x in cards:
        groups[parent[x]].append(x)
    rows = [[[], group, [] if y is None else [y]] for y, group in groups.items()]
    requests = {}
    for u, v in combinations(cards, 2):
        if (u, v) in late:
            requests[u, v] = [3]
        else:
            requests[u, v] = [2]
            if parent[u] != parent[v]:
                rows.append([[u], [], [v]])
    audit(cards, rows, 1, requests)
    return dict(feasible=True, minimum_rows=len(rows), rows=rows)


def wide(cards, requests, radius=2):
    """Any finite symmetric schedule on distinct cards, with a unique center self-match."""
    rows = []
    for x in cards:
        row = [[] for _ in range(2*radius+1)]
        row[radius].append(x)
        rows.append(row)
    for (u, v), times in requests.items():
        for d in times:
            x = next(i for i in range(2*radius+1)
                     if i != radius and 0 <= d-i <= 2*radius and d-i != radius)
            row = [[] for _ in range(2*radius+1)]
            row[x].append(u)
            row[d-x].append(v)
            rows.append(row)
    audit(cards, rows, radius, requests)
    return dict(row_count=len(rows), rows=rows)


def exact_cover(cards, late):
    """Independent optimum. Try every possible single row, then cover pair obligations."""
    pairs = list(combinations(cards, 2))
    choices = [set() for _ in range(len(cards) + len(pairs))]
    for row in product((-1, 0, 1, 2), repeat=len(cards)):
        cols = dict(zip(cards, row))
        mask = sum(1 << i for i, x in enumerate(row) if x == 1)
        for i, (a, b) in enumerate(pairs, len(cards)):
            if min(cols[a], cols[b]) < 0:
                continue
            if cols[a] + cols[b] != (3 if (a, b) in late else 2):
                break
            mask |= 1 << i
        else:
            for i in range(len(choices)):
                if mask >> i & 1:
                    choices[i].add(mask)

    @lru_cache(None)
    def best(required):
        if required == 0:
            return 0
        pivot = (required & -required).bit_length() - 1
        return min((1 + best(required ^ row) for row in choices[pivot]
                    if row & required == row), default=float("inf"))

    result = best((1 << len(choices))-1)
    return None if result == float("inf") else result


def verify():
    result = solve()
    if not check(result)["valid"] or result["first_lights"] != [2, 5, 8, 6, 0]:
        raise AssertionError("Incorrect example")
    if play(("AB", "ABC"))["components"] != [1, 3, 4, 4, 4]:
        raise AssertionError("Incorrect pin budgets")
    checked = Counter()
    for size in range(1, 6):
        cards = list(range(size))
        pairs = list(combinations(cards, 2))
        for mask in range(1 << len(pairs)):
            late = {pair for i, pair in enumerate(pairs) if mask >> i & 1}
            layout = thin(cards, late)
            if layout.get("minimum_rows") != exact_cover(cards, late):
                raise AssertionError((cards, late))
            checked["possible" if layout["feasible"] else "impossible"] += 1
    late = {(a, b) for a, b in combinations(LABELS, 2) if not set(a) & set(b)}
    if thin(LABELS, late)["minimum_rows"] != 16:
        raise AssertionError("Incorrect strict deck size")
    for radius in range(2, 8):
        wide("ABC", {("A", "B"): list(range(4*radius+1)), ("B", "C"): [0, 0, 1]}, radius)
    return dict(census=result["census"], strict_graphs=dict(checked), checked_radii=[2, 3, 4, 5, 6, 7],
                diagnostic_travel=[r["travel"] for r in identify()])


def compile_request(spec, mode):
    if not isinstance(spec, dict):
        raise ValueError("Expected a JSON object.")
    cards = spec.get("cards")
    if (not isinstance(cards, list) or not cards or not all(isinstance(x, str) and x for x in cards)
            or len(set(cards)) != len(cards)):
        raise ValueError("Supply distinct nonempty card names.")
    field = "late" if mode == "thin" else "flashes"
    if not {"cards", field} <= spec.keys() <= ({"cards", field} | ({"radius"} if mode == "wide" else set())):
        raise ValueError(f"Expected cards and {field}.")
    r = spec.get("radius", 2)
    if type(r) is not int or r < 2 or not isinstance(spec[field], list):
        raise ValueError("Use a radius of at least two and a list of requests.")
    requests = defaultdict(list)
    for item in spec[field]:
        if (not isinstance(item, list) or len(item) != (2 if mode == "thin" else 3)
                or item[0] not in cards or item[1] not in cards or item[0] == item[1]):
            raise ValueError(f"Invalid request {item!r}.")
        edge = tuple(sorted(item[:2], key=cards.index))
        if mode == "wide" and (type(item[2]) is not int or not 0 <= item[2] <= 4*r):
            raise ValueError(f"Use stops from zero through {4*r}.")
        requests[edge].append(3 if mode == "thin" else item[2])
    return thin(cards, set(requests)) if mode == "thin" else wide(cards, requests, r)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("solve", "check", "thin", "wide", "verify", "scan", "identify"),
                        default="solve")
    parser.add_argument("--pair", choices=LABELS, nargs=2, help="two cards for scan")
    parser.add_argument("--request", help="JSON object for check, thin or wide, or - for stdin")
    args = parser.parse_args()
    try:
        if args.pair and args.mode != "scan":
            parser.error("--pair requires --mode scan.")
        if args.request == "-":
            args.request = sys.stdin.read()
        if args.mode == "check":
            if args.request is None:
                parser.error("Supply a deck with --request.")
            result = check(json.loads(args.request))
        elif args.mode in ("thin", "wide"):
            if args.request is not None:
                spec = json.loads(args.request)
            elif args.mode == "thin":
                spec = {"cards": list(LABELS), "late": [[x, y] for x, y in combinations(LABELS, 2)
                                                        if not set(x) & set(y)]}
            else:
                spec = {"cards": list("ABCD"), "flashes": [[x, y, 5] for x, y in combinations("ABCD", 2)]}
            result = compile_request(spec, args.mode)
        elif args.request is not None:
            parser.error("Use --request with check, thin or wide.")
        elif args.mode == "scan":
            result = play(args.pair or ["AB", "ABC"])
        elif args.mode == "identify":
            result = identify()
        else:
            result = solve() if args.mode == "solve" else verify()
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps(result))


if __name__ == "__main__":
    main()

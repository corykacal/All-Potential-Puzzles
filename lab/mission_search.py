"""Search a catalog of six-flip missions, then package three on nine controls.

See research/spaces/mission_search.md. No files are read or written.
"""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import json
from math import factorial


OLD, NEW = "123", "ABC"
START = "12A3BC"
STATIONS = ("123", "456", "789")
PAIRS = ("12", "13", "23")
TRIPLES = tuple("".join(t) for t in combinations(OLD + NEW, 3)
                if t[0] in OLD and t[-1] in NEW)
CELLS = tuple(a + b for a in OLD for b in NEW)
ENDS = {t: tuple(i for i, c in enumerate(CELLS) if c[0] in t and c[1] in t)
        for t in TRIPLES}
TARGETS = tuple(a + b + x + c + y + z for a, b, c in permutations(OLD)
                for x, y, z in permutations(NEW) if a + b + x + c + y + z != START)


def profile(rules):
    """Return four anonymous schedule counts and masses of handoff components."""
    v, h, labels = [0] * 9, [0] * 9, list(range(9))
    for triple in rules:
        a, b = ENDS[triple]
        degrees = v if triple[1] in OLD else h
        degrees[a] += 1
        degrees[b] += 1
        if labels[a] != labels[b]:
            labels = [labels[a] if x == labels[b] else x for x in labels]
    if any(x + y == 0 for x, y in zip(v, h)):
        return None
    histogram = (36, 2 * sum(v), 2 * sum(h), sum(x*y for x, y in zip(v, h)))
    masses = Counter()
    for i, label in enumerate(labels):
        masses[label] += (2 + v[i]) * (2 + h[i])
    return histogram, tuple(sorted(masses.values()))


def catalog():
    # Eight edges are necessary for one component on nine cells. Reverse all
    # transfers together to put the smaller orientation count first.
    buckets = defaultdict(dict)
    for rules in combinations(TRIPLES, 8):
        if sum(t[1] in OLD for t in rules) > 4:
            continue
        result = profile(rules)
        if result is not None:
            histogram, sizes = result
            buckets[histogram][rules] = sizes
    return {hist: rows for hist, rows in buckets.items()
            if {1, 2, 3} <= {len(sizes) for sizes in rows.values()}}


def chains(rows):
    """Join by replacing one permission at each step, without a cubic scan."""
    for middle, sizes in rows.items():
        if len(sizes) != 2:
            continue
        by_size = defaultdict(list)
        for removed in middle:
            for added in TRIPLES:
                if added not in middle:
                    neighbor = tuple(sorted((set(middle) - {removed}) | {added}))
                    if neighbor in rows:
                        by_size[len(rows[neighbor])].append(neighbor)
        for left, right in product(by_size[1], by_size[3]):
            yield left, middle, right


def replay(word, rules):
    """Literal face test, independent of the nine-cell calculation."""
    if sorted(word) != list(OLD + NEW):
        return None
    active = set(OLD)
    route = [OLD]
    for x in word:
        active ^= {x}
        state = "".join(sorted(active))
        if not active or len(active) > 3 or (len(active) == 3 and state != NEW and state not in rules):
            return None
        route.append(state)
    return route


def windows(rules):
    left = sorted(a+b for a in OLD for b in NEW if OLD.replace(a, "") + b in rules)
    right = sorted(a+b for a in OLD for b in NEW if a + NEW.replace(b, "") in rules)
    return dict(left=left, right=right)


def tile_test(word, card):
    """Constant-size visual test on a permutation of the six tiles."""
    return (word[0] in OLD and word[-1] in NEW and sum(x in OLD for x in word[:3]) == 2
            and (word[1] in OLD or word[:2] in card["left"])
            and (word[-2] in NEW or word[-2:] in card["right"]))


def swaps(word):
    for i in range(5):
        yield word[:i] + word[i+1] + word[i] + word[i+2:]


def explore(start, words):
    todo, dist, ways, prev = [start], {start: 0}, {start: 1}, {}
    for u in todo:
        for w in swaps(u):
            if w not in words:
                continue
            if w not in dist:
                todo.append(w)
                dist[w] = dist[u] + 1
                ways[w] = 0
                prev[w] = u
            if dist[w] == dist[u] + 1:
                ways[w] += ways[u]
    return dist, ways, prev


def distance_map(rules):
    """Explore only the starting component for each mission in a candidate chain."""
    seen = {START: 0}
    todo = [START]
    for w in todo:
        for z in swaps(w):
            if z not in seen and replay(z, rules):
                seen[z] = seen[w] + 1
                todo.append(z)
    return seen


def verify(rules, histogram, sizes, target):
    """Enumerate all permutations, partition by swaps and reconstruct a shortest edit."""
    card = windows(rules)
    words = set()
    for p in permutations(OLD + NEW):
        w = "".join(p)
        legal = replay(w, rules) is not None
        if legal != tile_test(w, card):
            raise AssertionError("Tile test disagrees with switch replay")
        if legal:
            words.add(w)
    shapes = Counter("".join("-" if x in OLD else "+" for x in w) for w in words)
    expected = dict(zip(("--+-++", "-+--++", "--++-+", "-+-+-+"), histogram))
    if shapes != Counter(expected) or START not in words or target not in words:
        raise AssertionError("Schedule or endpoint mismatch")
    dist, ways, prev = explore(START, words)
    masses = [len(dist)]
    remaining = words - dist.keys()
    while remaining:
        group, _, _ = explore(min(remaining), remaining)
        masses.append(len(group))
        remaining.difference_update(group)
    if sorted(masses) != list(sizes):
        raise AssertionError("Swap components disagree with handoffs")
    path = []
    if target in dist:
        word = target
        while word != START:
            path.append(word)
            word = prev[word]
        path.append(START)
        path.reverse()
    return dict(triples=rules, windows=card, groups=sizes, swaps=dist.get(target), ways=ways.get(target, 0),
                route=path)


def rank(rows):
    """Maximize delay, then prefer a short second challenge and balanced groups."""
    distances = {}
    count = 0
    hits = []
    for trio in chains(rows):
        count += 1
        for rules in trio:
            if rules not in distances:
                distances[rules] = distance_map(rules)
        a, b, c = (distances[r] for r in trio)
        for target in TARGETS:
            if target in a and target in b and target not in c and a[target] > b[target]:
                concentration = sum(m*m for r in trio for m in rows[r])
                hits.append((b[target] - a[target], b[target], concentration, target, trio))
    return count, sorted(hits)


def describe(histogram, rows, rank_index):
    chain_count, hits = rank(rows)
    if not 0 <= rank_index < len(hits):
        raise ValueError(f"Select a zero-based rank among {len(hits)} challenges.")
    neg_gap, shorter, concentration, target, trio = hits[rank_index]
    reports = [verify(r, histogram, rows[r], target) for r in trio]
    if [r["swaps"] for r in reports] != [shorter - neg_gap, shorter, None]:
        raise AssertionError("Independent swap search disagrees with ranking")
    return dict(orders=sum(histogram), schedule=histogram, missions=len(rows),
                chains=chain_count, challenges=len(hits), rank=rank_index,
                start=START, target=target, transfers=dict(zip(PAIRS, reports)))


def physical(result, pair):
    """Produce one complete nine-control rule set in the face_lift.py format."""
    labels = {}
    allowed = set(STATIONS)
    for key, card in result["transfers"].items():
        ids = "".join(STATIONS[int(x)-1] for x in key)
        labels[key] = str.maketrans(OLD + NEW, ids)
        allowed.update(t.translate(labels[key]) for t in card["triples"])
    forbidden = []
    for k in (3, 4):
        for subset in combinations("123456789", k):
            if k == 3 and "".join(subset) in allowed:
                continue
            if k == 4 and any("".join(t) not in allowed for t in combinations(subset, 3)):
                continue
            forbidden.append(list(map(int, subset)))
    route = replay(START, result["transfers"][pair]["triples"])
    return dict(vertices=9, forbidden=forbidden,
                route=[list(map(int, s.translate(labels[pair]))) for s in route])


def small_catalog():
    """All direct two-by-two rules, including missing cross pairs and a full face."""
    cells = ("1A", "1B", "2A", "2B")
    triples = ("12A", "12B", "1AB", "2AB")
    result = defaultdict(set)
    for mask in range(1, 16):
        pairs = {"12", "AB"} | {c for i, c in enumerate(cells) if mask >> i & 1}
        eligible = [t for t in triples if all("".join(p) in pairs for p in combinations(t, 2))]
        for subset in range(1 << len(eligible)):
            allowed = set("12AB") | pairs | {t for i, t in enumerate(eligible) if subset >> i & 1}
            for full in range(1 + int(set(triples) <= allowed)):
                if full:
                    allowed.add("12AB")
                words = set()
                for word in permutations("12AB"):
                    active = set("12")
                    for x in word:
                        active ^= {x}
                        if "".join(sorted(active)) not in allowed:
                            break
                    else:
                        words.add(word)
                size, components = len(words), 0
                while words:
                    components += 1
                    todo = [words.pop()]
                    for w in todo:
                        for i in range(3):
                            z = w[:i] + (w[i+1], w[i]) + w[i+2:]
                            if z in words:
                                words.remove(z)
                                todo.append(z)
                result[size].add(components)
    return {count: sorted(values) for count, values in sorted(result.items())}


def minimum_tree(a, b):
    """A tight bound for a connected strategy graph on a complete a by b grid."""
    if not 2 <= a <= b:
        raise ValueError("Use 2 <= rows <= columns. Reverse the transfer if necessary.")
    ordinary, extra = 2*(a-1), a+1+2*(b-a)
    count = factorial(a-2)*factorial(b-2)*(
        (a-1)*(b-1)*(a*b+2*a+2) + min(ordinary, extra))
    rows = [list(range(b)) for _ in range(a)]
    links = [(i, i+1, 0) for i in range(a-1)]
    if extra < ordinary:
        rows = [list(range(1, b))] + [[0, *range(2, b), 1] for _ in range(a-1)]
        links = [(0, i, 0) for i in range(1, a)] + [(0, 1, 1)]
    triples = [[i+1, j+1, a+k+1] for i, j, k in links]
    for i, path in enumerate(rows):
        triples.extend([i+1, a+min(x, y)+1, a+max(x, y)+1] for x, y in zip(path, path[1:]))
    return dict(rows=a, columns=b, orders=count, mixed_triples=triples)


def check_tree(a, b):
    """Count shortest orders directly in face states for the small bound examples."""
    tree = minimum_tree(a, b)
    triples = {frozenset(t) for t in tree["mixed_triples"]}
    old = frozenset(range(1, a+1))
    new = frozenset(range(a+1, a+b+1))
    cells = [frozenset(t) for t in product(old, new)]
    connected = {cells[0]}
    todo = [cells[0]]
    for u in todo:
        for v in cells:
            if v not in connected and u | v in triples:
                connected.add(v)
                todo.append(v)
    layer = {old: 1}
    for _ in range(a+b):
        nxt = Counter()
        for f, n in layer.items():
            for x in f ^ new:
                z = f ^ {x}
                if z and (z <= old or z <= new or len(z) == 2 or z in triples):
                    nxt[z] += n
        layer = nxt
    if len(connected) != a*b or len(triples) != a*b-1 or layer[new] != tree["orders"]:
        raise AssertionError(f"Incorrect bound witness at {(a, b)}")


def check_physical(result):
    """Search the nine-control mechanism directly, including off-mission controls."""
    for key in PAIRS:
        spec = physical(result, key)
        stops = [sum(1 << (x-1) for x in t) for t in spec["forbidden"]]
        legal = {s for s in range(1, 1 << 9) if not any(s & t == t for t in stops)}
        route = [sum(1 << (x-1) for x in t) for t in spec["route"]]
        if len(legal) != 72 or not set(route) <= legal:
            raise AssertionError("Incorrect compiled rules")
        start, end = route[0], route[-1]
        todo, depth, ways = [start], {start: 0}, {start: 1}
        for state in todo:
            for bit in range(9):
                v = state ^ (1 << bit)
                if v not in legal:
                    continue
                if v not in depth:
                    depth[v], ways[v] = depth[state] + 1, 0
                    todo.append(v)
                if depth[v] == depth[state] + 1:
                    ways[v] += ways[state]
        if depth[end] != 6 or ways[end] != result["orders"]:
            raise AssertionError("A station transfer changed after assembly")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=["challenge", "catalog", "rules", "verify", "bound"],
                        default="challenge")
    parser.add_argument("--size", nargs=2, type=int, default=(3, 3), metavar=("ROWS", "COLS"),
                        help="station sizes for --mode bound")
    parser.add_argument("--orders", type=int, default=72)
    parser.add_argument("--rank", type=int, default=0)
    parser.add_argument("--pair", choices=PAIRS, default="12")
    args = parser.parse_args()
    if args.mode == "bound":
        try:
            print(json.dumps(minimum_tree(*args.size)))
        except ValueError as exc:
            parser.error(str(exc))
        return
    buckets = catalog()
    if args.mode in ("catalog", "verify"):
        result = {"two_by_two": small_catalog(), "three_by_three": []}
        for hist, rows in sorted(buckets.items(), key=lambda item: (sum(item[0]), item[0])):
            counts = Counter(len(x) for x in rows.values())
            result["three_by_three"].append(dict(orders=sum(hist), schedule=hist,
                                                  boards=dict(sorted(counts.items())),
                                                  chains=sum(1 for _ in chains(rows))))
            if args.mode == "verify":
                for rules, sizes in rows.items():
                    verify(rules, hist, sizes, TARGETS[0])
                check_physical(describe(hist, rows, 0))
        if args.mode == "verify":
            for a in range(2, 8):
                for b in range(a, 9):
                    check_tree(a, b)
            result["verified"] = sum(map(len, buckets.values()))
    else:
        choices = [hist for hist in buckets if sum(hist) == args.orders]
        if len(choices) != 1:
            parser.error("Choose a listed order count from --mode catalog.")
        try:
            result = describe(choices[0], buckets[choices[0]], args.rank)
        except ValueError as exc:
            parser.error(str(exc))
        if args.mode == "rules":
            result = physical(result, args.pair)
    print(json.dumps(result))


if __name__ == "__main__":
    main()

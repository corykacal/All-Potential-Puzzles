"""Small exact signed-trace compiler and checks. See research/boards/branch_back.md."""
from collections import defaultdict
from itertools import combinations, product
import unittest

if __package__:
    from .branch_slots import Kit, validate
else:
    from branch_slots import Kit, validate


def signed(rows, colors):
    edges = [defaultdict(set) for _ in colors]
    for a, row in enumerate(rows, 1):
        for i, j in enumerate(row):
            if j is not None:
                edges[i][a, colors[j]].add(j)
                edges[j][-a, colors[i]].add(i)
    return colors, edges


def same(left, starts, right, others):
    """Equality of unions of languages of finite traces by subset exploration."""
    def grouped(graph, states):
        groups = defaultdict(set)
        for v in states:
            groups[graph[0][v]].add(v)
        return groups

    def next_sets(graph, states):
        groups = defaultdict(set)
        for v in states:
            for symbol, targets in graph[1][v].items():
                groups[symbol].update(targets)
        return groups

    a, b = grouped(left, starts), grouped(right, others)
    seen = set()
    stack = []
    while True:
        if a.keys() != b.keys():
            return False
        for k in a:
            pair = frozenset(a[k]), frozenset(b[k])
            if pair not in seen:
                seen.add(pair)
                stack.append(pair)
        if not stack:
            return True
        u, v = stack.pop()
        a, b = next_sets(left, u), next_sets(right, v)


def quotient(rows, colors):
    ref = signed(rows, colors)
    reps, types = [], []
    for v in range(len(colors)):
        for i, r in enumerate(reps):
            if same(ref, [v], ref, [r]):
                types.append(i)
                break
        else:
            types.append(len(reps))
            reps.append(v)
    return (tuple(tuple(types[row[v]] if row[v] is not None else None for v in reps)
                  for row in rows), reps)


def covers(ref, sources, width):
    """All inclusion-minimal sets covering the requested inverse traces."""
    accepted = []
    for k in range(min(width, len(sources))+1):
        for choice in combinations(sources, k):
            if any(s.issubset(choice) for s in accepted):
                continue
            if same(ref, sources, ref, choice):
                accepted.append(frozenset(choice))
    return accepted


def reached(rows):
    queue, seen = [0], {0}
    for v in queue:
        for row in rows:
            w = row[v]
            if w is not None and w not in seen:
                seen.add(w)
                queue.append(w)
    return seen


def repair(rows, labels):
    """Splice inaccessible cycles into the forward reachable part in place."""
    while len(inside := reached(rows)) < len(labels):
        outside = set(range(len(labels)))-inside
        predecessor = {row[i]: (i, a) for a, row in enumerate(rows) for i in outside
                       if row[i] is not None}
        y, path = min(outside), set()
        while y not in path:
            path.add(y)
            y, _ = predecessor[y]
        v, a = predecessor[y]
        u = min(i for i in inside if labels[i] == labels[v])
        rows[a][v], rows[a][u] = rows[a][u], rows[a][v]
        if not inside < reached(rows):
            raise AssertionError("cycle splice failed")


def reserve(allowed, count, caps, first=0):
    """Backtrack over unordered mandatory sets for the copies of one target."""
    if not count:
        return []
    for i in range(first, len(allowed)):
        choice = allowed[i]
        if all(caps[v] for v in choice):
            need = list(caps)
            for v in choice:
                need[v] -= 1
            more = reserve(allowed, count-1, need, i)
            if more is not None:
                return [choice]+more
    return None


def assign(rows, labels, m, width, demands):
    seats = [[v for v, x in enumerate(labels) if x == i] for i in range(len(m))]
    physical = []
    for a, row in enumerate(rows):
        destinations = [None]*len(labels)
        for w, targets in enumerate(seats):
            sources, allowed = demands[a, w]
            if sum(m[v] for v in sources) > width*m[w]:
                return None
            plan = reserve(allowed, m[w], m)
            if plan is None:
                return None
            left = {v: seats[v].copy() for v in sources}
            free = []
            for target, choice in zip(targets, plan):
                for v in choice:
                    destinations[left[v].pop()] = target
                free.extend([target]*(width-len(choice)))
            for copies in left.values():
                for seat in copies:
                    destinations[seat] = free.pop()
        physical.append(destinations)
    repair(physical, labels)
    branches = []
    for row in physical:
        used = [0]*len(row)
        bank = [[None]*len(row) for _ in range(width)]
        for i, j in enumerate(row):
            if j is not None:
                bank[used[j]][i] = j
                used[j] += 1
        branches.append(tuple(map(tuple, bank)))
    return tuple(branches)


def trace_kit(rows, colors, width, budget):
    """Least seat count through budget. Initial state and seat are both 0."""
    rows = validate(rows)
    if len(colors) != len(rows[0]) or width < 1 or budget < 1:
        raise ValueError("invalid colors, width or budget")
    if len(reached(rows)) != len(colors):
        raise ValueError("reference states must be forward reachable")
    rows, reps = quotient(rows, colors)
    ref = signed(rows, tuple(colors[v] for v in reps))
    n = len(reps)
    demands = {}
    for a, row in enumerate(rows):
        for w in range(n):
            sources = [v for v in range(n) if row[v] == w]
            demands[a, w] = sources, covers(ref, sources, width)
    free_start = any(0 in row for row in rows)
    for total in range(n, budget+1):
        for cuts in combinations(range(1, total), n-1):
            m = tuple(b-a for a, b in zip((0,)+cuts, cuts+(total,)))
            if not free_start and m[0] != 1:
                continue
            labels = tuple(v for v in range(n) for _ in range(m[v]))
            branches = assign(rows, labels, m, width, demands)
            if branches is not None:
                return Kit(tuple(reps[v] for v in labels), branches)
    return None


def decode(kit):
    return tuple(tuple(next((w for w in targets if w is not None), None)
                       for targets in zip(*bank)) for bank in kit.branches)


def reset(n):
    # Reverse the red numbering to put the start first.
    return (tuple(min(v+1, n-1) for v in range(n))+(n,),
            (n,)*n+(n-1,)), (0,)*n+(1,)


def direct_size(rows, colors, width, budget):
    """Independent tiny oracle. Try every forward wiring over the named states."""
    ref = signed(rows, colors)
    for size in range(len(colors), budget+1):
        for rest in product(range(len(colors)), repeat=size-1):
            labels = (0,)+rest
            if len(set(labels)) != len(colors):
                continue
            banks = []
            for row in rows:
                choices = [[j for j in range(size) if labels[j] == row[v]]
                           if row[v] is not None else [None] for v in labels]
                banks.append([op for op in product(*choices)
                              if all(op.count(j) <= width for j in range(size))])
            for table in product(*banks):
                if len(reached(table)) == size:
                    physical = signed(table, [colors[v] for v in labels])
                    if same(ref, [0], physical, [0]):
                        return size
    return None


def unary_cost(row, colors):
    """Compute width from saturated cycles grouped by predecessor colors."""
    blocks = [defaultdict(set) for _ in row]
    for v, w in enumerate(row):
        if w is not None:
            blocks[w][colors[v]].add(v)
    d = max(1, max(map(len, blocks)))
    for start in range(len(row)):
        path, v = [], start
        while v is not None and v not in path:
            path.append(v)
            v = row[v]
        if v != start or any(len(blocks[w]) < d for w in path):
            continue
        if any(len(blocks[row[u]][colors[u]]) > 1 for u in path):
            return d+1
    return d


class SignedBack(unittest.TestCase):
    def check(self, rows, colors, width, expected):
        kit = trace_kit(rows, colors, width, expected)
        self.assertIsNotNone(kit)
        self.assertEqual(len(kit.visible), expected)
        for bank in kit.branches:
            for branch in bank:
                land = [v for v in branch if v is not None]
                self.assertEqual(len(land), len(set(land)))
            for targets in zip(*bank):
                self.assertLessEqual(sum(x is not None for x in targets), 1)
        table = decode(kit)
        self.assertEqual(len(reached(table)), expected)
        ref = signed(rows, colors)
        actual = signed(table, [colors[v] for v in kit.visible])
        for s, v in enumerate(kit.visible):
            self.assertTrue(same(actual, [s], ref, [v]))

    def test_resets(self):
        for n in range(2, 7):
            table, colors = reset(n)
            self.assertEqual(len(quotient(table, colors)[1]), n+1)
            for b in range(2, n+1):
                copies = (n-2)//(b-1)+1
                self.check(table, colors, b, n-1+2*copies)

    def test_merged_readings(self):
        self.check(((1, 2, 0),), (0, 0, 0), 1, 1)

    def test_minimal_forward(self):
        for d in (2, 3, 4):
            r, g, t = 2*d, 2*d+1, 2*d+2
            rows = (tuple(range(1, r))+(0, r, g, g),
                    (g,)*d+(r,)*d+(r, g, t),
                    (t,)*r+(r, g, t))
            colors = (0,)*g+(1, 0)
            self.check(rows, colors, d+1, 2*d+4)
            self.assertIsNone(trace_kit(rows, colors, d, 2*d+4))

    def test_collective_cover(self):
        rows = ((3, 3, 3, None, None), (4, None, 4, None, None),
                (None, 4, 4, None, None))
        ref = signed(rows, (0, 0, 0, 0, 1))
        self.assertEqual(set(covers(ref, [0, 1, 2], 2)),
                         {frozenset([2]), frozenset([0, 1])})

    def test_cycle_splice(self):
        rows = [[0, 1, 2, 3]]
        repair(rows, [0]*4)
        self.assertEqual(len(reached(rows)), 4)
        self.assertEqual(set(rows[0]), set(range(4)))

    def test_small(self):
        # Compare against every allowed forward wiring through three seats.
        # Use distinct trace types, so the oracle needs no equivalence quotient.
        for rows in product(product((0, 1, None), repeat=2), repeat=2):
            if len(reached(rows)) != 2:
                continue
            for colors in [(0, 1), (0, 0)]:
                ref = signed(rows, colors)
                if same(ref, [0], ref, [1]):
                    continue
                for b in (1, 2):
                    size = direct_size(rows, colors, b, 3)
                    kit = trace_kit(rows, colors, b, 3)
                    self.assertEqual(len(kit.visible) if kit else None, size)

    def test_grouped_unary(self):
        # Compare the cycle criterion to bounded integer feasibility on 3 states.
        for row in product((None, 0, 1, 2), repeat=3):
            for colors in product(range(3), repeat=3):
                best = 4
                for m in product((1, 2, 3), repeat=3):
                    load = [0]*3
                    group = defaultdict(int)
                    for i, j in enumerate(row):
                        if j is not None:
                            load[j] += m[i]
                            group[j, colors[i]] += m[i]
                    if all(s >= m[j] for (j, _), s in group.items()):
                        best = min(best, max(1, max((s+w-1)//w
                                                   for s, w in zip(load, m))))
                self.assertEqual(unary_cost(row, colors), best)


if __name__ == "__main__":
    unittest.main()

"""Small independent replays of the inverse-automaton reduction in trace_price.md."""
from itertools import product
import unittest

if __package__:
    from .test_branch_back import reached, same, signed
else:
    from test_branch_back import reached, same, signed


def intersect(machines):
    start = (0,)*len(machines)
    states = [start]
    for q in states:
        if all(s in finals for s, (_, finals) in zip(q, machines)):
            return True
        for a, sign in product(range(len(machines[0][0])), (1, -1)):
            dest = []
            for s, (rows, _) in zip(q, machines):
                row = rows[a]
                dest.append(row[s] if sign == 1 else row.index(s) if s in row else None)
            if None not in dest and tuple(dest) not in states:
                states.append(tuple(dest))
    return False


def reference(machines, pad):
    names = ['u0', 'u1', 'g', 's', 't']
    k = len(machines)
    states = {}
    single = {'u0': 0, 'u1': 1}

    def put(a, source, dest):
        row = states.setdefault(a, {})
        if source in row:
            raise AssertionError("conflicting transitions")
        row[source] = dest

    put('P', 'u0', 'u1')
    put('P', 'u1', 'u0')
    put('only-g', 'g', 'g')
    for j in (0, 1):
        u = names[j]
        put(('C', j), u, 'g')
        put('B', u, 't')
        put('D', u, 's')
        for a in range(len(machines[0][0])):
            p = ('uj', j, a)
            single[p] = j
            names.append(p)
            put(('L', a), u, p)
            put(('R', a), u, p)
            put(('E', a, j), p, 'g')
    for i, (rows, finals) in enumerate(machines):
        for v in range(len(rows[0])):
            q = ('q', i, v)
            names.append(q)
            put(('access', q), 's', q)
            put('B', q, 't' if v == 0 else 'g')
            put('D', q, 's')
            if v not in finals:
                for j in (0, 1):
                    put(('C', j), q, 'g')
            for a, row in enumerate(rows):
                if row[v] is not None:
                    p = ('j', i, a, v)
                    names.append(p)
                    put(('L', a), q, p)
                    put(('R', a), ('q', i, row[v]), p)
                    for j in (0, 1):
                        put(('E', a, j), p, 'g')
                else:
                    put(('L', a), q, 'g')
                if v not in row:
                    put(('R', a), q, 'g')
    h = 2*len(names) if pad else 0
    for i in range(h):
        v = ('extra', i)
        names.append(v)
        put(('access', v), 's', v)
        put('B', v, 't')
    for v in names:
        if v not in single and v != 'g':
            put(('private', v), v, 'g')
        if v not in names[:2]:
            put('P', v, v)
    for row in states.values():
        row['g'] = 'g'
    index = {v: i for i, v in enumerate(names)}
    rows = tuple(tuple(index.get(row.get(v)) for v in names) for row in states.values())
    slots = [(i, j) for i, v in enumerate(names) for j in (0, 1) if single.get(v, j) == j]
    ids = {s: i for i, s in enumerate(slots)}
    lift = tuple(tuple(None if row[i] is None else
                       ids[row[i], 1-j if a == 'P' and i < 2 else j]
                       for i, j in slots) for a, row in zip(states, rows))
    return rows, lift, [index['q', i, 0] for i in range(k)], k+h+1


class TracePrice(unittest.TestCase):
    def test_translated_markers(self):
        # Compare directly visible marker sets to the lifted graph's edges.
        # Each rotation runs through all columns before the base repeats.
        for n in range(3, 7):
            size = 2*n
            for mask in range(1, 1 << (n//2)):
                def adjacent(i, j):
                    gap = abs(i-j) % n
                    step = min(gap, n-gap)
                    return step == 0 or mask & (1 << (step-1))

                edges = [(1 << i) | (1 << j)
                         for i in range(size) for j in range(i)
                         if adjacent(i, j)]
                layers = []
                for d in range(1, n+1):
                    if not adjacent(0, d):
                        continue
                    # Row entries are the markers reached by B.
                    row = list(range(n))*2
                    if d != n:
                        row[d], row[n] = row[n], row[d]
                    layers.append(row)
                best = size
                for chosen in range(1 << size):
                    hit = all(chosen & edge for edge in edges)
                    sources = [i for i in range(size) if chosen & (1 << i)]
                    actual = all(len({row[(i+shift) % size] for i in sources}) == n
                                 for row in layers for shift in range(size))
                    self.assertEqual(hit, actual, (n, mask, chosen))
                    if actual:
                        best = min(best, len(sources))
                independent = max(
                    subset.bit_count() for subset in range(1 << n)
                    if all(not adjacent(i, j) for i in range(n) for j in range(i)
                           if subset & (1 << i) and subset & (1 << j)))
                self.assertEqual(best, size - independent)

    def test_one_cover(self):
        partial = [(None, None), (0, None), (1, None), (None, 0),
                   (None, 1), (0, 1), (1, 0)]
        options = [((row,), {goal}) for row in partial for goal in (0, 1)]
        for machines in product(options, repeat=2):
            rows, _, starts, _ = reference(machines, False)
            g = signed(rows, [0]*len(rows[0]))
            self.assertEqual(same(g, starts, g, starts+[0, 1]), not intersect(machines))

    def test_complete_replay(self):
        # Two signed generators. The only route to state 1 of the first
        # automaton starts by reversing the first generator.
        a = (((None, 0), (0, 1)), {1})
        b = (((1, 0), (0, 1)), {0})
        for machines in ((a, b), (a, a), (b, b)):
            rows, lift, starts, width = reference(machines, True)
            n, seats = len(rows[0]), len(lift[0])
            self.assertLess(seats, 2*n)
            self.assertEqual(len(reached(rows)), n)
            self.assertEqual(len(reached(lift)), seats)
            self.assertEqual(max(row.count(i) for row in rows for i in range(n)), width+1)
            self.assertEqual(max(row.count(i) for row in lift for i in range(seats)), width)
            ref = signed(rows, [0]*n)
            kit = signed(lift, [0]*seats)
            self.assertEqual(same(ref, [0], kit, [0]), not intersect(machines))


if __name__ == "__main__":
    unittest.main()

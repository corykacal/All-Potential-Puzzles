"""Total two-button reduction and signed-language checks for trace_binary.md."""
from collections import Counter, defaultdict
from itertools import product
import unittest

if __package__:
    from .test_branch_back import reached
    from .test_trace_price import intersect
else:
    from test_branch_back import reached
    from test_trace_price import intersect


def columns(machines):
    """Build named columns first. None is the sole all-words state."""
    names = ['u0', 'u1', 'sink', 's', 't']
    singles = {'u0': 0, 'u1': 1, 'sink': 0}
    table = defaultdict(dict)

    def put(key, x, y):
        if x in table[key]:
            raise ValueError("not a partial injection in an input automaton")
        table[key][x] = y

    degree = len(machines[0][0])
    for j in (0, 1):
        u = names[j]
        put('P', u, names[1-j])
        put(('C', j), u, None)
        put('B', u, 't')
        put('D', u, 's')
        for a in range(degree):
            v = ('loop', j, a)
            names.append(v)
            singles[v] = j
            put(('L', a), u, v)
            put(('R', a), u, v)
            put(('test', a, j), v, None)
    for i, (rows, accepting) in enumerate(machines):
        for q in range(len(rows[0])):
            v = ('machine', i, q)
            names.append(v)
            put('B', v, 't' if q == 0 else None)
            put('D', v, 's')
            put(('access', v), 's', v)
            if q not in accepting:
                for j in (0, 1):
                    put(('C', j), v, None)
            for a, row in enumerate(rows):
                if row[q] is None:
                    put(('L', a), v, None)
                else:
                    z = ('junction', i, q, a)
                    names.append(z)
                    put(('L', a), v, z)
                    put(('R', a), ('machine', i, row[q]), z)
                    for j in (0, 1):
                        put(('test', a, j), z, None)
                if q not in row:
                    put(('R', a), v, None)
    old = len(names)
    extras = [('extra', i) for i in range(2*old)]
    for v in extras:
        put('B', v, 't')
        put(('access', v), 's', v)
    names += ['other']+extras
    for v in names:
        if v not in singles or v == 'sink':
            put(('private', v), v, None)
    default = {v: ('sink' if i < old else 'other') for i, v in enumerate(names)}
    identity = {v: v for v in names}
    full = {a: (identity if a == 'P' else default) | row for a, row in table.items()}
    reset = dict.fromkeys(names)
    full['guard'] = reset
    phases = [reset, *full.values(), reset]+[identity]*(len(full)+1)
    return names, phases, singles, len(machines)+len(extras)+1


def binary(machines, mode='reference'):
    """Return two full forward maps and the universal slots.

    Use 'split' for the smaller width and 'plain' for the larger width.
    """
    names, phases, singles, width = columns(machines)
    length = len(phases)
    copies = {v: ((singles[v],) if v in singles else (0, 1))
              if mode == 'split' else (0,) for v in names}
    states = [(v, j, a) for v in names for j in copies[v] for a in range(length)]
    ids = {s: i for i, s in enumerate(states)}
    g = range(len(states), len(states)+(1 if mode == 'reference' else 3*length))
    arow, brow, used = [], [], 0
    for v, j, a in states:
        arow.append(ids[v, j, (a+1) % length])
        w = phases[a][v]
        if w is None:
            brow.append(g[used % len(g)])
            used += 1
        else:
            brow.append(ids[w, j if j in copies[w] else copies[w][0], a])
    arow.extend([*g[1:], g[0]])
    brow.extend(g)
    base = {v: i*length for i, v in enumerate(names)}
    labels = [base[v]+a for v, _, a in states]+[length*len(names)]*len(g)
    return (tuple(arow), tuple(brow)), g, width, labels


def automaton(rows):
    """Index both signs independently from the two actual forward maps."""
    arrows = [[(t,) for t in row] for row in rows]
    for row in rows:
        rev = [[] for _ in row]
        for s, t in enumerate(row):
            rev[t].append(s)
        arrows.append(rev)
    return arrows


def advance(states, row, universal):
    targets = frozenset(t for s in states for t in row[s])
    return None if any(t in universal for t in targets) else targets


def covers(edges, source, choices, universal):
    """Test containment in a union on arbitrary signed words."""
    start = (frozenset({source}), frozenset(choices))
    seen, queue = {start}, [start]
    for u, v in queue:
        for row in edges:
            x = None if u is None else advance(u, row, universal)
            y = advance(v, row, universal)
            if y is None or (x is not None and x <= y):
                continue
            if not y:
                return False
            if (x, y) not in seen:
                seen.add((x, y))
                queue.append((x, y))
    return True


def equivalent(ref, model):
    """Exact local trace criterion on the projection of the full seat graph."""
    labels = model[3]
    if labels[0] != 0:
        return False
    for actual, expected in zip(model[0], ref[0]):
        if any(labels[actual[s]] != expected[labels[s]] for s in range(len(labels))):
            return False
    edges = automaton(ref[0])
    for actual, expected in zip(automaton(model[0])[2:], edges[2:]):
        for i, arrivals in enumerate(actual):
            target = labels[i]
            if target in ref[1]:
                continue  # the universal copies already have both inverse moves
            choices = {labels[j] for j in arrivals}
            for missing in set(expected[target])-choices:
                if not covers(edges, missing, choices, ref[1]):
                    return False
    return True


class Binary(unittest.TestCase):
    def check(self, machines):
        ref = binary(machines)
        split = binary(machines, 'split')
        plain = binary(machines, 'plain')
        size = len(ref[0][0])
        for model in (ref, split, plain):
            (a, b), g, threshold, _ = model
            self.assertEqual(len(a), len(b))
            self.assertEqual(len(set(a)), len(a))
            self.assertEqual(len(reached((a, b))), len(a))
            self.assertLessEqual(len(a), 2*size)
            self.assertTrue(all(a[x] in g and b[x] == x for x in g))
            if model is not ref:
                self.assertEqual(max(Counter(b).values()), threshold+(model is plain))
        self.assertEqual(equivalent(ref, split), not intersect(machines))
        self.assertTrue(equivalent(ref, plain))

    def test_multiple_letters(self):
        a = (((None, 0), (0, 1)), {1})
        b = (((1, 0), (0, 1)), {0})
        for machines in ((a, b), (a, a), (b, b)):
            self.check(machines)

    def test_one_letter(self):
        rows = [(None, None), (None, 0), (0, None), (1, 0)]
        for first, second in product(rows, repeat=2):
            self.check((((first,), {1}), ((second,), {0})))


if __name__ == "__main__":
    unittest.main()

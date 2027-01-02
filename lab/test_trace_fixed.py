"""Independent finite replays for research/boards/trace_fixed.md."""
from collections import Counter, defaultdict
from itertools import product
import unittest

if __package__:
    from .test_branch_back import reached
    from .test_trace_binary import automaton, covers, equivalent
    from .test_trace_price import intersect
else:
    from test_branch_back import reached
    from test_trace_binary import automaton, covers, equivalent
    from test_trace_price import intersect


def table(machines, width):
    """Build named total columns. None denotes the universal state."""
    assert machines and width >= 2
    depth = max(1, (len(machines)-1).bit_length())
    leaves = 1 << depth
    alphabet = range(len(machines[0][0]))
    names, single = [], {}
    columns = defaultdict(dict)

    def connect(button, x, y):
        assert x not in columns[button]
        columns[button][x] = y

    for j in (0, 1):
        arm = [('arm', j, t) for t in range(depth+1)]
        names.extend(arm)
        single.update(dict.fromkeys(arm, j))
        for x, y in zip(arm, arm[1:]):
            connect('Z', x, y)
        connect('H', arm[-1], 'T')
        for a in alphabet:
            turn = ('turn', j, a)
            names.append(turn)
            single[turn] = j
            for side in 'LR':
                connect((side, a), arm[0], turn)
        dead = ('dead', j)
        names.append(dead)
        single[dead] = j
        connect(('C', 1-j), arm[0], dead)

    names.append('T')
    for i in range(width-2):
        extra = ('extra', i)
        names.append(extra)
        connect('H', extra, 'T')
    # Binary heap. Internal nodes 1..leaves-1, starts at leaves..2*leaves-1.
    names.extend(range(1, leaves))
    for x in range(2, leaves):
        connect('Z', x, x//2)
    connect('H', 1, 'T')
    for i in range(leaves):
        rows, accepting = machines[i % len(machines)]
        assert len(rows) == len(alphabet)
        for q in range(len(rows[0])):
            x = ('state', i, q)
            names.append(x)
            if not q:
                connect('Z', x, (leaves+i)//2)
            if q in accepting:
                dead = ('dead', i, q)
                names.append(dead)
                for j in (0, 1):
                    connect(('C', j), x, dead)
            for a, row in enumerate(rows):
                if row[q] is not None:
                    junction = ('junction', i, q, a)
                    names.append(junction)
                    connect(('L', a), x, junction)
                    connect(('R', a), ('state', i, row[q]), junction)

    for x in names:
        if x not in single or x in (('dead', 0), ('dead', 1)):
            connect(('access', x), 'T', x)
    columns['P'] = {x: x for x in names}
    for j in (0, 1):
        columns['P']['arm', j, 0] = ('arm', 1-j, 0)
    columns['Q'] = {}
    assert len(set(names)) == len(names)
    return names, dict(columns), single, depth


def binary(data, mode):
    """Expand the actual two maps. Each external universal arrival gets a slot."""
    names, columns, single, _ = data
    n, m, s = len(names), len(columns), len(single)
    identities = max(m+1, ((2*n-s)*(m+2)+s-1)//s)
    phases = [{}, *columns.values(), {}]+[{x: x for x in names}]*identities
    d = len(phases)
    copies = {x: ((single[x],) if x in single else (0, 1))
              if mode == 'split' else (0,) for x in names}
    blocks = [(x, j) for x in names for j in copies[x]]
    index = {p: i*d for i, p in enumerate(blocks)}
    base = {x: i*d for i, x in enumerate(names)}
    a, b, labels = [], [], []
    first, count = len(blocks)*d, 0
    for x, j in blocks:
        for t, row in enumerate(phases):
            labels.append(base[x]+t)
            a.append(index[x, j]+(t+1) % d)
            y = row.get(x)
            if y is None:
                b.append(first + (count if mode != 'ref' else 0))
                count += 1
            else:
                b.append(index[y, single.get(y, j) if mode == 'split' else 0]+t)
    slots = {'ref': 1, 'bounded': n*d}.get(mode, count)
    ring = range(first, first+slots)
    a.extend([*ring[1:], first])
    b.extend(ring)
    labels.extend([n*d]*len(ring))
    return (a, b), ring, d, labels


def named_graph(data):
    names, columns, _, _ = data
    ids = {x: i for i, x in enumerate(names+[None])}
    rows = [[ids[row.get(x)] for x in ids] for row in columns.values()]
    return ids, automaton(rows)


def probe_signatures(data, ids, edges):
    """Forward executions, inverse access, inverse depth and junction probes."""
    _, columns, _, depth = data
    key = {a: i for i, a in enumerate(columns)}

    def rev(a):
        return key[a]+len(key)

    probes = [(rev(a),) for a in columns]
    prefixes = [(rev('Z'),)*n for n in range(depth+1)]
    prefixes += [(rev(a),) for a in columns if isinstance(a, tuple) and a[0] == 'L']
    for prefix in prefixes:
        for j in (0, 1):
            probes.append(prefix + (key['C', j], rev('Q')))

    def works(x, word):
        now = {x}
        for a in word:
            now = {t for s in now for t in edges[a][s]}
        return bool(now)
    return {tuple(works(x, word) for word in probes) for x in ids.values()}


class FixedWidth(unittest.TestCase):
    def check(self, machines, width=2, expand=False):
        data = table(machines, width)
        ids, edges = named_graph(data)
        self.assertEqual(len(probe_signatures(data, ids, edges)), len(ids))
        special = {ids['arm', j, data[3]] for j in (0, 1)}
        incoming = set(edges[len(data[1])+list(data[1]).index('H')][ids['T']])
        self.assertEqual(len(incoming), width+1)
        empty = not intersect(machines)
        for x in incoming:
            self.assertEqual(covers(edges, x, incoming-{x}, {ids[None]}),
                             empty and x in special)
            if x in special:
                self.assertEqual(covers(edges, x, {ids[1]}, {ids[None]}), empty)

        if expand:
            ref = binary(data, 'ref')
            for mode in ('ref', 'bounded', 'plain', 'split'):
                model = ref if mode == 'ref' else binary(data, mode)
                (a, b), ring, d, _ = model
                self.assertEqual(len(set(a)), len(a))
                self.assertEqual(len(reached((a, b))), len(a))
                self.assertLessEqual(len(a), 2*len(ref[0][0]))
                self.assertTrue(all(a[x] in ring and b[x] == x for x in ring))
                if mode != 'ref':
                    loads = Counter(b)
                    self.assertEqual(max(loads.values()), width+(mode != 'split'))
                    self.assertEqual(equivalent(ref, model), empty or mode != 'split')
                    if mode == 'bounded':
                        self.assertEqual(sum(k > width for k in loads.values()), 1)
                        self.assertEqual(len(a), 2*(len(ref[0][0])-1))
                    if mode == 'split':
                        self.assertLessEqual(len(a), 2*(len(ref[0][0])-1))
                else:
                    # Each nonuniversal phase cycle has a common unique
                    # longest run of B inverse successes, between two guards.
                    m = len(data[1])
                    destinations = set(b)
                    self.assertGreater(d-m-2, m)
                    for start in range(0, ring.start, d):
                        self.assertNotIn(start, destinations)
                        self.assertNotIn(start+m+1, destinations)
                        self.assertTrue(all(i in destinations
                                            for i in range(start+m+2, start+d)))

    def test_small(self):
        for x, y in product(((None, None), (0, None), (1, 0), (None, 0)), repeat=2):
            self.check((((x,), {0}), ((y,), {1})))

    def test_depth(self):
        cycle = ((1, 2, 0), (0, 1, 2))
        triple = tuple((cycle, {0, 1, 2}-{i}) for i in range(3))
        self.assertFalse(intersect(triple))
        self.assertTrue(all(intersect(triple[:i]+triple[i+1:]) for i in range(3)))
        self.check(triple, expand=True)
        self.check(triple+triple[:2], 3)
        self.check(triple[:1]*5, 4)

    def test_binary(self):
        x = (((None, 0), (0, 1)), {1})  # only an inverse reaches 1
        y = (((1, 0), (0, 1)), {0})
        self.check((x, x), expand=True)
        self.check((x, y), expand=True)
        self.check((y,), 3, expand=True)


def colored(machines):
    """A different table with two colors and pairwise forward distinction."""
    names = ['u0', 'u1', 'M', 'F', 'S', 'T', 'X']
    single = {'u0': 0, 'u1': 1, 'M': 0, 'F': 0}
    alphabet = range(len(machines[0][0]))
    table = defaultdict(dict)

    def put(a, x, y):
        assert x not in table[a]
        table[a][x] = y

    for a in alphabet:
        bad = ('error', a)
        names.append(bad)
        for side in 'LR':
            put((side, a), 'X', bad)
    for j in (0, 1):
        put(('C', j), 'X', 'M')
    put('D', 'X', 'S')
    put(('access', 'X'), 'S', 'X')
    for copy in (0, 1, 2):
        for j in (0, 1):
            x = 'u'+str(j) if copy == 0 else ('mask', copy, j)
            partner = 'u'+str(1-j) if copy == 0 else ('mask', copy, 1-j)
            put('P', x, partner)
            put('H', x, 'T')
            put('D', x, 'S')
            if copy == 0:
                put(('C', j), x, 'M')
            else:
                names.append(x)
                put(('access', x), 'S', x)
            for a in alphabet:
                turn = ('turn', copy, j, a)
                names.append(turn)
                if copy == 0:
                    single[turn] = j
                for side in 'LR':
                    put((side, a), x, turn)
                put(('E', a, j), turn, 'M')

    for i, (rows, accepting) in enumerate(machines):
        for q in range(len(rows[0])):
            x = ('state', i, q)
            names.append(x)
            put(('access', x), 'S', x)
            put('D', x, 'S')
            if q == 0:
                put('H', x, 'T')
            if q not in accepting:
                for j in (0, 1):
                    put(('C', j), x, 'M')
            for a, row in enumerate(rows):
                if row[q] is None:
                    put(('L', a), x, ('error', a))
                else:
                    z = ('junction', i, q, a)
                    names.append(z)
                    put(('L', a), x, z)
                    put(('R', a), ('state', i, row[q]), z)
                if q not in row:
                    put(('R', a), x, ('error', a))

    n = len(names)
    extras = [('extra', i) for i in range(2*n)]
    for x in extras:
        put('H', x, 'T')
        put(('access', x), 'S', x)
    names += ['other'] + extras
    for x in names:
        if x not in single or x == 'F':
            put(('private', x), x, 'M')
    default = {x: ('F' if i < n else 'other') for i, x in enumerate(names)}
    identity = {x: x for x in names}
    columns = [(identity if a == 'P' else default) | row for a, row in table.items()]
    return names, columns, single, len(machines)+len(extras)+5


def display(data, split):
    names, columns, single, width = data
    identity = {x: x for x in names}
    m = len(columns)
    phases = [identity, *columns, identity] + [identity]*(m+1)
    d = len(phases)
    seats = [(x, j) for x in names for j in (
        (single[x],) if split and x in single else (0, 1) if split else (0,))]
    index = {pair: i*d for i, pair in enumerate(seats)}
    base = {x: i*d for i, x in enumerate(names)}
    a, b, colors, labels = [], [], [], []
    for x, j in seats:
        for t, column in enumerate(phases):
            y = column[x]
            a.append(index[x, j]+(t+1) % d)
            b.append(index[y, single.get(y, j) if split else 0]+t)
            labels.append(base[x]+t)
            colors.append(t > m+1 or (1 <= t <= m and x == 'M'))
    return (a, b), colors, labels


def forward_signatures(rows, colors, m):
    """The long green run detects phase. A rotation and one B detect state."""
    a, b = rows
    d = 2*m+3
    signatures = set()
    for i in range(0, len(a), d):
        assert a[i:i+d] == [*range(i+1, i+d), i]
        assert not colors[i] and not colors[i+m+1] and all(colors[i+m+2:i+d])
        signatures.add((tuple(colors[i:i+d]), tuple(colors[b[x]]
                        for x in range(i+1, i+m+1))))
    return d*len(signatures)


def colored_equivalent(ref, kit):
    rows, colors, _ = ref
    actual, seen, labels = kit
    assert labels[0] == 0
    assert all(colors[j] == seen[i] for i, j in enumerate(labels))
    for r, s in zip(rows, actual):
        assert all(labels[y] == r[labels[i]] for i, y in enumerate(s))
    graph = automaton(rows)

    def covers_color(x, choices):
        """Inclusion by subset pairs, pruning a contained left subset."""
        initial = frozenset(v for v in choices if colors[v] == colors[x])
        pairs = [(frozenset({x}), initial)]
        visited = set(pairs)
        for left, right in pairs:
            if not right:
                return False
            for arrows in graph:
                a = {s for v in left for s in arrows[v]}
                b = {s for v in right for s in arrows[v]}
                for color in {colors[s] for s in a-b}:
                    u = frozenset(s for s in a if colors[s] == color)
                    v = frozenset(s for s in b if colors[s] == color)
                    if (u, v) not in visited:
                        pairs.append((u, v))
                        visited.add((u, v))
        return True

    for r, s in zip(graph[2:], automaton(actual)[2:]):
        for i, sources in enumerate(s):
            choices = {labels[v] for v in sources}
            for x in set(r[labels[i]])-choices:
                if not covers_color(x, choices):
                    return False
    return True


class ForwardDistinct(unittest.TestCase):
    def test_two_colors(self):
        x = (((None, 0), (0, 1)), {1})
        y = (((1, 0), (0, 1)), {0})
        for machines in ((x, x), (x, y), (y, y)):
            data = colored(machines)
            ref, split = display(data, False), display(data, True)
            self.assertEqual(forward_signatures(*ref[:2], len(data[1])), len(ref[1]))
            for model, price in ((ref, data[3]+1), (split, data[3])):
                a, b = model[0]
                self.assertEqual(len(set(a)), len(a))
                self.assertEqual(len(reached((a, b))), len(a))
                self.assertEqual(max(Counter(b).values()), price)
                self.assertLessEqual(len(a), 2*len(ref[1]))
            self.assertEqual(colored_equivalent(ref, split), not intersect(machines))

if __name__ == '__main__':
    unittest.main()

"""Exact signed-language and width checks for research/boards/trace_narrow.md."""
from collections import Counter, defaultdict
from itertools import product
import unittest

if __package__:
    from .test_trace_price import intersect
else:
    from test_trace_price import intersect


class Table:
    """Store only changes to identity columns. Tags are visible roles."""

    def __init__(self, width, sheets):
        self.width, self.sheets = width, sheets
        self.tags = {}
        self.cols = defaultdict(dict)
        self.duplicate = set()
        self.origin = {}
        self.probes = defaultdict(dict)

    def state(self, x, tag=None):
        tag = x if tag is None else tag
        assert self.tags.setdefault(x, tag) == tag
        return x

    def move(self, a, x, y):
        assert self.cols[a].setdefault(x, y) == y

    def terminal(self, a, key):
        x = self.state(('end', a, key))
        self.move(a, x, self.state(('tail', a, key)))
        return x

    def mirror(self, x, columns):
        shadow = self.state(('mirror', x), ('copy', self.tags[x]))
        for a in columns:
            self.move(a, x, shadow)
        self.move('back', shadow, x)

    def block(self, tag, special, names, paired=True):
        """Return a dictionary. Keys are special labels or (sheet, name, mask)."""
        out = {}
        for s in special:
            x = self.state((tag, s), tag)
            self.probes[tag][x] = (None, s if len(special) > 1 else 0)
            out[s] = x
        for i, name in enumerate(names):
            for j, m in product(range(self.sheets if paired else 1), range(self.width)):
                x = self.state((tag, j, i, m), tag)
                out[j, name, m] = x
                self.probes[tag][x] = (self.sheets*i+j if paired else i, m)
                if paired:
                    self.move(('access', tag, i), ('gate', j, m), x)
        return out

    def add_queries(self):
        for tag, level in self.probes.items():
            maximum = max(c for c, _ in level.values() if c is not None)
            i = 0
            while maximum:
                maximum //= self.sheets
                i += 1
                following = {}
                for x, (code, mask) in level.items():
                    for q in range(2):
                        if code is None:
                            data = (None, mask)
                        else:
                            rest, digit = divmod(code, self.sheets)
                            data = (rest, (mask + q*digit) % self.width)
                        y = self.state(('probe', tag, i, data), ('probe', tag, i))
                        following[y] = data
                        self.move(q, x, y)
                level = following
            for x, (code, mask) in level.items():
                for q in range(2):
                    answer = mask if code is None else (mask+q) % self.width
                    self.move(q, x, self.terminal(q, (tag, answer)))


def compile_table(machines, width=2, sheets=2):
    assert width >= sheets >= 2
    table = Table(width, sheets)
    t = table.state('T')
    table.move('H', t, table.terminal('H', 'exit'))
    table.duplicate.add(t)
    for j, i in product(range(sheets), range(width)):
        x = table.state(('gate', j, i), 'gate')
        table.origin[x] = j
        table.move('H', x, t)
        table.move('P', x, ('gate', j, (i+1) % width))
        table.mirror(x, ['Z'])
        for q, answer in enumerate((i, (i+j) % width)):
            table.move(q, x, table.terminal(q, ('gate', answer)))
    top = table.block('top', range(sheets), [0])
    for j in range(sheets):
        table.move('Z', top[j], ('gate', j, 0))
        for m in range(width):
            table.move('Z', top[j, 0, m], ('gate', j, m))

    states, success, steps = [], set(), defaultdict(dict)
    starts, sentinels = [], []
    for i, (rows, finals) in enumerate(machines):
        starts.append((i, 0))
        sentinels.append(('wait', i))
        for s in range(len(rows[0])):
            v, sink = (i, s), ('sink', i, s)
            states.extend((v, sink))
            success.add(sink)
            if s not in finals:
                success.add(v)
            for a, row in enumerate(rows):
                if row[s] is not None:
                    steps[a][v] = (i, row[s])
    states.extend(sentinels)
    leaves = [table.block(('leaf', h), [h], states) for h in range(sheets)]
    for h, leaf in enumerate(leaves):
        other = (h+1) % sheets
        table.move('P', leaf[h], leaves[other][other])
        for key in leaf.keys()-{h}:
            table.move('P', leaf[key], leaves[other][key])
        for a in range(len(machines[0][0])):
            left, right = {}, {}
            for s in states:
                if s[0] in ('wait', 'sink'):
                    left[s] = right[s] = s
                else:
                    left[s] = right[s] = ('sink', *s)
            for v, w in steps[a].items():
                left[v] = right[w] = v
            joint = table.block(('junction', h, a), [h], list(dict.fromkeys(left.values())))
            for x in joint.values():
                table.mirror(x, [('L', a), ('R', a)])
            for sign, mapping in (('L', left), ('R', right)):
                table.move((sign, a), leaf[h], joint[h])
                for j, s, m in leaf.keys()-{h}:
                    table.move((sign, a), leaf[j, s, m], joint[j, mapping[s], m])

        # Group names upward. Each new name gets at most two old names.
        for button in ('Z', 'Y'):
            if button == 'Z':
                pools = [[x for pair in zip(starts, sentinels) for x in pair]]
            else:
                pools = [[x for x in states if (x in success) == ok] for ok in (False, True)]
            layer, level = leaf, 0
            while any(len(p) > 1 for p in pools):
                links, parents = {}, []
                for k, pool in enumerate(pools):
                    for idx, name in enumerate(pool):
                        links[name] = (k, idx//2)
                    parents.append([(k, i) for i in range((len(pool)+1)//2)])
                pools = parents
                parent = table.block((button, h, level), [h], sum(pools, []))
                table.move(button, layer[h], parent[h])
                for child, new in links.items():
                    for j, m in product(range(sheets), range(width)):
                        table.move(button, layer[j, child, m], parent[j, new, m])
                level += 1
                layer = parent
            if button == 'Z':
                table.move('Z', layer[h], top[h])
                for j, m in product(range(sheets), range(width)):
                    table.move('Z', layer[j, pools[0][0], m], top[j, 0, m])
            else:
                last = table.block(('final', h), [h], [0, 1], paired=False)
                table.move('Y', layer[h], last[h])
                for k, pool in enumerate(pools):
                    for j, m in product(range(sheets), range(width)):
                        table.move('Y', layer[j, pool[0], m], last[0, k, m])
                    for m in range(width):
                        terminal = table.terminal('Y', (h, k, m))
                        table.move('Y', last[0, k, m], terminal)
                table.move('Y', last[h], table.terminal('Y', (h, 1, 0)))
    table.add_queries()
    return table


def missing(table, source, choices):
    """Use exact antichains. A smaller candidate pool is a harder obligation."""
    reverse, incident = {}, defaultdict(set)
    for a, col in table.cols.items():
        rev = defaultdict(list)
        for x, y in col.items():
            incident[x].add(a)
            incident[y].add(a)
            rev[y].append(x)
        reverse[a] = rev

    def move(x, a, inv):
        row = table.cols[a]
        if not inv:
            return (row.get(x, x),)
        return (*reverse[a].get(x, ()),) + (() if x in row else (x,))

    start = source, frozenset(choices)
    seen = defaultdict(set)
    seen[source].add(start[1])
    words, queue = {start: ()}, [start]
    for u, pool in queue:
        if u in pool or pool not in seen[u]:
            continue
        touched = set(incident[u])
        for x in pool:
            touched.update(incident[x])
        for a, inv in product(touched, (False, True)):
            for v in move(u, a, inv):
                others = frozenset(w for x in pool for w in move(x, a, inv)
                                   if table.tags[w] == table.tags[v])
                if not others:
                    return words[u, pool]+((a, inv, v),)
                if v in others or any(s <= others for s in seen[v]):
                    continue
                seen[v] = {s for s in seen[v] if not others < s}
                seen[v].add(others)
                words[v, others] = words[u, pool]+((a, inv, v),)
                queue.append((v, others))
    return None


def forward_check(table):
    labels = table.tags.copy()
    while True:
        grouped = {}
        new = {}
        for x, old in labels.items():
            sign = (old, tuple(labels[col.get(x, x)] for col in table.cols.values()))
            new[x] = grouped.setdefault(sign, len(grouped))
        if len(set(labels.values())) == len(grouped):
            counts = Counter(new.values())
            return [x for x in new if counts[new[x]] > 1]
        labels = new


def assignment(table, count):
    """Start each target copy with a full row. Balance the remaining arrivals."""
    assert 1 <= count <= table.sheets
    return {v: j if j < count else ((j-count)*table.width+v[-1]) % count
            for v, j in table.origin.items()}


def loads(table, count):
    destinations = assignment(table, count)
    copies = {x: (range(count) if x in table.duplicate else (0,)) for x in table.tags}
    paths = defaultdict(set)
    peak = Counter()
    for a, col in table.cols.items():
        load = Counter()
        for x in table.tags:
            y = col.get(x, x)
            for j in copies[x]:
                idx = destinations.get(x, j) if len(copies[y]) > 1 else 0
                if len(copies[x]) < len(copies[y]):
                    assert a == 'H' and y == 'T' and x in table.origin
                load[y, idx] += 1
                paths[x, j].add((y, idx))
        peak[a] = max(load.values())
    queue = [((('leaf', 0), 0), 0)]
    seen = set(queue)
    for x in queue:
        for y in paths[x]-seen:
            queue.append(y)
            seen.add(y)
    assert len(seen) == sum(map(len, copies.values()))
    return peak


def binary(table, split):
    """The target T and bridge W have no phase cycles."""
    columns = list(table.cols.values())
    hpos = list(table.cols).index('H')
    bridge = ('end', 'H', 'exit')
    tail = ('tail', 'H', 'exit')
    ordinary = [x for x in table.tags if x not in ('T', bridge)]
    tags = {tag: i for i, tag in enumerate(dict.fromkeys(table.tags.values()))}
    h = len(tags).bit_length()
    d = len(columns)+2*h+3
    base = {x: i*d for i, x in enumerate(ordinary)}
    t = len(ordinary)*d
    w = t+(table.sheets if split else 1)
    a, b, colors = [], [], []
    for x in ordinary:
        i = base[x]
        a.extend(range(i+1, i+d))
        a.append(i)
        for r, col in enumerate(columns):
            y = col.get(x, x)
            if y == 'T':
                b.append(t+(table.origin[x] if split else 0))
            else:
                b.append(base[y]+r)
        b.extend(range(i+len(columns), i+d))
        colors.extend([0]*(len(columns)+1)+[1]*(h+1)+[0])
        colors.extend((tags[table.tags[x]] >> j) & 1 for j in range(h))
    a.extend(range(t, w+1))
    b.extend([w]*(w-t)+[base[tail]+hpos])
    colors.extend([0]*(w-t)+[1])
    return (a, b), colors, base[(('leaf', 0), 0)], t


def includes(rows, colors, source, others):
    """Direct signed comparison on the actual binary graph, independent of tags."""
    backwards = []
    for row in rows:
        reverse = [[] for _ in row]
        for i, j in enumerate(row):
            reverse[j].append(i)
        backwards.append(reverse)
    actions = [*backwards, *[[(x,) for x in row] for row in rows]]
    start = source, frozenset(x for x in others if colors[x] == colors[source])
    queue, seen = [start], defaultdict(set)
    seen[source].add(start[1])
    for u, pool in queue:
        if not pool:
            return False
        if pool not in seen[u]:
            continue
        for move in actions:
            for v in move[u]:
                candidates = frozenset(y for x in pool for y in move[x] if colors[y] == colors[v])
                old = seen[v]
                if v in candidates or any(s <= candidates for s in old):
                    continue
                seen[v] = {s for s in old if not candidates < s}
                seen[v].add(candidates)
                queue.append((v, candidates))
    return True


class Narrow(unittest.TestCase):
    def check(self, machines, width=2, sheets=2):
        table = compile_table(machines, width, sheets)
        self.assertFalse(forward_check(table))
        for count in range(1, sheets+1):
            peak = loads(table, count)
            self.assertEqual(peak.pop('H'), (sheets*width+count-1)//count)
            self.assertLessEqual(max(peak.values()), sheets)
        common = intersect(machines)
        gate = set(table.origin)
        for x in gate:
            if common:
                self.assertIsNotNone(missing(table, x, gate-{x}))
            else:
                for j in set(range(sheets))-{table.origin[x]}:
                    other = {v for v in gate if table.origin[v] == j}
                    self.assertIsNone(missing(table, x, other))
        return table

    def test_machines(self):
        x = (((None, 0), (0, 1)), {1})  # an inverse is necessary
        y = (((1, 0), (0, 1)), {0})
        self.check([x, x])
        self.check([x, y], 3, 3)
        self.check([y, y], 4, 3)
        cycle = ((1, 2, 0), (0, 1, 2))
        triple = tuple((cycle, {0, 1, 2}-{i}) for i in range(3))
        self.assertFalse(intersect(triple))
        self.assertTrue(all(intersect(triple[:i]+triple[i+1:]) for i in range(3)))
        self.check(triple)

    def test_one_extra_seat(self):
        for finals, width in ((set(), 2), ({1}, 2), (set(), 3)):
            table = self.check([(((None, 0),), finals)], width)
            ref, kit = binary(table, False), binary(table, True)
            self.assertEqual(len(kit[1]), len(ref[1])+1)
            for (a, b), colors, root, target in (ref, kit):
                self.assertEqual(len(set(a)), len(colors))
                self.assertEqual(max(Counter(b).values()), width if colors is kit[1] else 2*width)
                reached, queue = {root}, [root]
                for x in queue:
                    for y in (a[x], b[x]):
                        if y not in reached:
                            reached.add(y)
                            queue.append(y)
                self.assertEqual(len(reached), len(colors))
            # Check every missing predecessor at each target copy. In the
            # common-word case, check exclusion even against all other roots.
            rows, colors, _, target = ref
            full = {x for x, y in enumerate(rows[1]) if y == target}
            for t in (target, target+1):
                allowed = {x for x, y in enumerate(kit[0][1]) if y == t}
                for x in full-allowed:
                    self.assertEqual(includes(rows, colors, x, full-{x} if finals else allowed),
                                     not finals)


if __name__ == '__main__':
    unittest.main()

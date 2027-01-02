"""Exact tests on the named columns of research/boards/trace_distinct.md."""
from collections import Counter, defaultdict
from itertools import product
import unittest

if __package__:
    from .test_trace_price import intersect
else:
    from test_trace_price import intersect


def answers(bit, mask, last=False):
    pattern = ((("0011", "1100"), ("0101", "1010")) if last else
               (("1000", "0100", "0011"), ("0010", "0001", "1100")))
    return tuple(map(int, pattern[bit][mask]))


def build(row, finals, machines, b):
    """One generator, four-bit codes. State 2 is a sentinel, 3 an absorber
    for a single machine. For two complete one-state machines, 2 and 3
    are their respective sentinels.
    """
    cmds, tags, groups = defaultdict(dict), {}, {}
    singles = set()

    def add(x, tag, index=None):
        tags[x] = tag
        if index is not None:
            singles.add(x)
            groups[x] = index
        return x

    def put(a, x, y):
        if x != y:
            assert x not in cmds[a] or cmds[a][x] == y
            cmds[a][x] = y

    # At each Y level, merge only within a success or failure class.
    classes = defaultdict(list)
    for z in range(4):
        success = z not in finals and (z < 2 or (machines == 1 and z == 3))
        classes[int(success)].append(z)
    first, second = {}, {}
    for status, names in classes.items():
        for i in range(0, len(names), 2):
            parent = len(second)
            second[parent] = status
            for z in names[i:i+2]:
                first[z] = parent
    target = add('T', 'T')
    roots, access = [], []
    for j in range(2):
        end = [add(('end', j, r), ('end', j, r), 0) for r in range(2)]
        for role, bits, size in (('U', 4, 4), ('J', 4, 4),
                                 ('Z3', 3, machines), ('Z2', 2, 1), ('S', 1, 1),
                                 ('Y3', 3, len(second)), ('Y2', 2, len(classes)),
                                 ('Y1', 1, len(classes))):
            tag = role, j
            stop = {}
            for history in product(range(2), repeat=bits):
                key = ('stop', tag, history)
                stop[history] = add(key, key, 0)
            for depth in range(bits):
                left = bits-depth
                suffixes = 1 + ((size-1) >> max(0, depth-1))
                for code in [None, *range(suffixes)]:
                    special = code is None
                    masks = product(*([range(3)]*(left-1)), range(2))
                    for mask in ([()] if special else masks):
                        for old in ([(0,)*depth] if special else product(range(2), repeat=depth)):
                            label = (tag, depth, old)
                            shared = depth or role == 'Y1'
                            x = add((label, code, mask), label,
                                    j if special else (0 if shared else None))
                            # At a core with >=2 bits prepend a fixed zero.
                            number = 0 if special else code
                            if depth == 0 and left >= 2:
                                number *= 2
                            out = (0,)*4 if special else answers(number % 2, mask[0], left == 1)
                            for i, r in enumerate(out):
                                new = old+(r,)
                                key = ((tag, depth+1, new), None if special else number//2, mask[1:])
                                put(i, x, stop[new] if left == 1 else key)
                            if depth:
                                continue

                            if not special:
                                access.append(x)

                            def dest(name, z, side=j):
                                return (((name, side), 0, ()), z,
                                        mask if name in ('U', 'J') else mask[1:])

                            if role == 'S':
                                roots.append(x)
                                put('H', x, target)
                            if role == 'Z3':
                                put('Z', x, dest('Z2', None if special else 0))
                            if role == 'Z2':
                                put('Z', x, dest('S', code))
                            if role == 'Y3':
                                put('Y', x, dest('Y2', None if special else second[code]))
                            if role == 'Y2':
                                put('Y', x, dest('Y1', code))
                            if role == 'Y1':
                                put('Y', x, end[int(special or code == 1)])
                            if role != 'U':
                                continue
                            put('P', x, dest('U', code, 1-j))
                            if special or machines == 2 or code in (0, 2):
                                put('Z', x, dest('Z3', None if special else code % 2))
                            put('Y', x, dest('Y3', None if special else first[code]))
                            if special or code >= 2:
                                l = r = code
                            else:
                                l = row[code] if row[code] is not None else 3
                                r = code if code in row else 3
                            put('L', x, dest('J', l))
                            put('R', x, dest('J', r))

    assert len(roots) == 6 and b >= len(roots)
    for i in range(b-len(roots)):
        x = add(('pad', i), ('pad', i))
        put('H', x, target)
        access.append(x)
    for x in access:
        put(('access', x), target, x)
    assert all(y in tags for col in cmds.values() for y in col.values())
    return tags, cmds, singles, groups


def contained(tags, cmds, x, choices):
    """Exact signed subset search until a shared endpoint is reached.
    Private access acts as identity before then, or supplies extra returns.
    """
    index = {s: i for i, s in enumerate(tags)}
    colors = list(tags.values())
    roles = defaultdict(list)
    for i, color in enumerate(colors):
        roles[color].append(i)
    actions = []
    for name, col in cmds.items():
        if isinstance(name, tuple):
            continue
        forward = [(index[col.get(y, y)],) for y in tags]
        reverse = [[] for _ in tags]
        for i, (j,) in enumerate(forward):
            reverse[j].append(i)
        actions.extend((forward, reverse))

    def steps(u):
        for row in actions:
            for v in row[u]:
                if v == u and all(w in row[w] for w in roles[colors[u]]):
                    continue
                yield v, {w: tuple(z for z in row[w] if colors[z] == colors[v])
                          for w in roles[colors[u]]}

    start = index[x], frozenset(index[v] for v in choices if tags[x] == tags[v])
    queue, seen, cache = [start], {start}, {}
    for u, candidates in queue:
        if not candidates:
            return False
        if u in candidates:
            continue
        assert u != index['T']
        if u not in cache:
            cache[u] = list(steps(u))
        for v, destinations in cache[u]:
            item = v, frozenset(z for w in candidates for z in destinations[w])
            if item not in seen:
                queue.append(item)
                seen.add(item)
    return True


class Distinct(unittest.TestCase):
    def test_masks(self):
        out = {(i, j): answers(i, j) for i, j in product(range(2), range(3))}
        self.assertEqual(len(set(out.values()) | {(0,)*4}), 7)
        zero = [{j for j in range(3) if not out[i, j][q]}
                for i, q in product(range(2), range(4))]
        self.assertTrue(all(len(x) == 2 for x in zero))
        self.assertTrue(all(x & y for x, y in product(zero, repeat=2)))

        terminal = {answers(i, j, True) for i, j in product(range(2), repeat=2)}
        self.assertEqual(len(terminal | {(0,)*4}), 5)
        for bit in range(2):
            masks = [answers(bit, j, True) for j in range(2)]
            self.assertTrue(all(sum(pair) == 1 for pair in zip(*masks)))

    def check(self, row, finals, machines=1, b=6):
        tags, cmds, singles, group = build(row, finals, machines, b)
        start = ((('U', 0), 0, ()), None, ())
        sig = {}
        for x, tag in tags.items():
            probe = [tag]
            for q in range(4):
                y = x
                for _ in range(4):
                    y = cmds[q].get(y, y)
                    probe.append(tags[y])
            self.assertNotIn(tuple(probe), sig)
            sig[tuple(probe)] = x

        for split in (False, True):
            seats = {x: ((group[x],) if x in singles else (0, 1))
                     if split else (0,) for x in tags}
            edges, peak = defaultdict(set), 0
            for cmd, col in cmds.items():
                count = Counter()
                for x, y in col.items():
                    if split and x in singles and y not in singles:
                        # Only the two omitted root arrivals need coverage.
                        self.assertEqual((cmd, y), ('H', 'T'))
                    if y not in col:
                        for j in seats[y]:
                            count.setdefault((y, j), 1)
                    for j in seats[x]:
                        v = y, (group[y] if split and y in singles else j)
                        edges[x, j].add(v)
                        count[v] += 1
                if cmd != 'H':
                    self.assertLessEqual(max(count.values()), 6)
                peak = max(peak, max(count.values()))
            q = [(start, 0)]
            visited = set(q)
            for u in q:
                for v in edges[u]-visited:
                    visited.add(v)
                    q.append(v)
            self.assertEqual(len(visited), sum(map(len, seats.values())))
            self.assertEqual(peak, b+1-int(split))

        inputs = [((row,), finals)] if machines == 1 else [
            (((0,),), {0} if i in finals else set()) for i in range(2)]
        incoming = {x for x, y in cmds['H'].items() if y == 'T'} | {'T'}
        self.assertEqual(len(incoming), b+1)
        for x in incoming & singles:
            self.assertEqual(contained(tags, cmds, x, incoming-{x}), not intersect(inputs))

    def test_walks(self):
        self.check((None, 0), {1})
        self.check((None, 0), set())
        self.check((1, 0), {0})
        self.check((0, 1), {0}, 2)
        self.check((0, 1), {0, 1}, 2, 10)


if __name__ == '__main__':
    unittest.main()

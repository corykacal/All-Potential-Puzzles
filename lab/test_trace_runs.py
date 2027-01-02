"""Four scans and a fixed address reader for research/words/trace_runs.md."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
import unittest

if __package__:
    from . import fixed_v as v
else:
    import fixed_v as v


def evaluate(table, degree=None):
    """Use only moved source addresses. The trie is the compact reader input."""
    if degree == 0:
        return 0
    tree = [{}]
    moved = set()
    for u, w in table:
        if u == w:
            continue
        p = 0
        for b in u:
            if b not in tree[p]:
                tree[p][b] = len(tree)
                tree.append({})
            p = tree[p][b]
        moved.add(p)
    root = 0
    for b in '000':
        if b not in tree[root]:
            return 0
        root = tree[root][b]
    # One accumulated number for all paths or a vector by exact length.
    unit = (1,)+(0,)*((degree or 1)-1)
    zero = (0,)*len(unit)

    def add(x, y):
        return tuple(a+b for a, b in zip(x, y))

    score = 0
    level = [(root, (), 0, '00', zero)]
    while level:
        bucket = defaultdict(lambda: zero)
        for node, fields, _, _, acc in level:
            if node in moved and len(fields) == 2:
                s, t = fields
                weights = unit if t == 1 else acc
                if s == 0:
                    score += sum(weights)
                elif s >= 2:
                    bucket[s] = add(bucket[s], weights)
        nxt = []
        for node, fields, partial, tail, acc in level:
            if len(fields) == 2 and fields[1] >= 2 and tail[0] == '1':
                # Next rows of the present length are strictly shorter
                # than every descendant. Test the penultimate bit once.
                w = bucket[fields[1]]
                acc = add(acc, w if degree is None else (0,)+w[:-1])
            for b, child in tree[node].items():
                if len(fields) == 2:
                    nxt.append((child, fields, 0, tail[1]+b, acc))
                elif b == '0':
                    nxt.append((child, fields+(partial,), 0, '00', zero))
                else:
                    nxt.append((child, fields, partial+1, '00', zero))
        level = nxt
    return score


def compose(first, second):
    """Overlay complete tables by sweeping their intermediate columns."""
    a = iter(sorted((q, p) for p, q in first))
    b = iter(second)
    q, p = next(a)
    r, s = next(b)
    out = []
    while True:
        if q.startswith(r):
            out.append((p, s+q[len(r):]))
        else:
            assert r.startswith(q)
            out.append((p+r[len(q):], s))
        try:
            # A coarse interval ends with its last all-ones descendant.
            advance_a = '0' not in r[len(q):]
            advance_b = '0' not in q[len(r):]
            if advance_a:
                q, p = next(a)
            if advance_b:
                r, s = next(b)
        except StopIteration:
            return v.reduce_table(out)


def swaps(pairs, check=False):
    image = {}
    for a, b in pairs:
        assert a not in image and b not in image
        image[a], image[b] = b, a
    prefixes = {x[:i] for x in image for i in range(len(x))}
    assert not prefixes.intersection(image)
    fringe = {p+b for p in prefixes for b in '01'}-prefixes-image.keys()
    result = v.reduce_table([*image.items(), *((x, x) for x in fringe)] or [('', '')])
    if check:
        for a, b in pairs:
            # Independently replay both directions on the fixed generators.
            assert v.table(v.swap(a, b)) == swaps([(a, b)])
    return result


def subset(loops, letters, alphabet):
    """DFA for S0* a1 S1* ... ar Sr* by subset construction."""
    states = [frozenset({0})]
    idx = {states[0]: 0}
    delta = {a: [] for a in alphabet}
    for z in states:
        for a in alphabet:
            nxt = frozenset({s for s in z if a in loops[s]} |
                            {s+1 for s in z if s < len(letters) and letters[s] == a})
            if nxt not in idx:
                idx[nxt] = len(states)
                states.append(nxt)
            delta[a].append(idx[nxt])
    return delta, {i for i, z in enumerate(states) if len(letters) in z}


def build(patterns, alphabet='ab', check=False, multiplicities=None):
    """Compile marked-position patterns and optionally a one-state NFA."""
    labels, start, end = [], set(), set()
    edges = {a: [] for a in alphabet}

    def state(src, dst):
        labels.append('1'*src+'0'+'1'*dst+'0')
        return len(labels)-1

    def install(src, dst, pre, post, cut, gap):
        delta, final = post
        count = len(next(iter(delta.values())))
        w = {(t, live): state(src, dst) for t in range(count) for live in (False, True)}
        end.update(x for (t, _), x in w.items() if t in final)
        for (t, live), x in w.items():
            for a in alphabet:
                ok = live and a in gap
                edges[a].append((x, w[delta[a][t], ok], int(live)))
        if cut is None:
            start.add(w[0, False])
            return
        rev, initial = pre
        left = [state(src, dst) for _ in next(iter(rev.values()))]
        start.update(left[t] for t in initial)
        for a in alphabet:
            for dest, source in enumerate(rev[a]):
                edges[a].append((left[source], left[dest], None))
        edges[cut].append((left[0], w[0, True], 0))

    port = 2
    for loops, letters in patterns:
        r = len(letters)
        assert len(loops) == r+1
        if not r:
            install(0, 1, None, subset(loops, '', alphabet), None, '')
            continue
        route = [0, *range(port, port+r-1), 1]
        port += r-1
        for k, a in enumerate(letters):
            pre = subset(loops[:k+1][::-1], letters[:k][::-1], alphabet)
            post = subset(loops[k+1:], letters[k+1:], alphabet)
            install(route[k], route[k+1], pre, post, a, loops[k+1])

    if multiplicities is not None:
        # One start-final state with a positive number of loops per symbol.
        length = {a: (1, 1) for a in alphabet}
        install(0, 1, None, (length, {0}), None, '')
        for a in alphabet:
            for _ in range(multiplicities[a]):
                for left, right in product(range(2), repeat=2):
                    install(port if left else 0, port if right else 1,
                            (length, {left}), (length, {right}), a, '')

    # Fresh rejecting sink. All missing exits are completed to it.
    sink = state(0, 1)
    for a in alphabet:
        present = {x for x, _, _ in edges[a]}
        edges[a].extend((x, sink, 0) for x in range(len(labels)) if x not in present)
    height = max(map(len, labels))
    bits = len(labels).bit_length()
    width = max(map(len, edges.values())).bit_length()

    def cell(j, x, displaced=0):
        return f'0{j}{displaced}'+labels[x].ljust(height, '0')+f'{x:0{bits}b}0'

    marker = swaps([(cell(0, x), cell(1, x)) for x in start], check)
    guard = swaps([(cell(j, x), cell(j, x, 1)) for x in end for j in range(2)], check)
    steps = {}
    for a, arcs in edges.items():
        degree = Counter(x for x, _, _ in arcs)
        choices = {x: iter(v.full_code(n)) for x, n in degree.items()}
        first, second = [], []
        for e, (x, y, flag) in enumerate(arcs):
            out = next(choices[x])
            tag = '' if flag is None else f'{e:0{width}b}{flag}0'
            for j in range(2):
                spare = f'1{j}{e:0{width}b}'
                first.append((cell(j, x)+out, spare))
                second.append((spare, cell(j, y)+tag))
        steps[a] = compose(swaps(first, check), swaps(second, check))

    def probe(word):
        forward = (('', ''),)
        for a in word:
            forward = compose(forward, steps[a])
        reverse = sorted((y, x) for x, y in forward)
        half = compose(compose(compose(reverse, marker), forward), guard)
        return compose(half, half)
    return probe


def direct(pattern, word):
    """Enumerate all choices of strictly increasing jump positions."""
    loops, letters = pattern
    count = 0
    for picks in combinations(range(len(word)), len(letters)):
        if ''.join(word[i] for i in picks) != letters:
            continue
        bounds = (-1, *picks, len(word))
        count += all(all(a in loops[j] for a in word[x+1:y])
                     for j, (x, y) in enumerate(zip(bounds, bounds[1:])))
    return count


class RunScores(unittest.TestCase):
    def test_chains(self):
        for r in range(1, 5):
            probe = build([(('a',)*(r+1), 'a'*r)], 'a', check=(r == 2))
            for n in range(11):
                table = probe('a'*n)
                self.assertEqual(evaluate(table, r), comb(n, r))
                self.assertEqual(evaluate(table), comb(n, r))
                self.assertEqual(evaluate(table, r-1), 0)
                self.assertEqual(sum(u != w for u, w in table), 4*r*max(0, n-r+1))
                self.assertEqual(compose(table, table), (('', ''),))

    def test_mix(self):
        # The first and last marked letters may be valid separately yet
        # incompatible. A repeated channel doubles its contribution.
        patterns = [(('a',), ''), (('ab', 'b'), 'a'), (('ab', 'a', 'ab'), 'ab'),
                    (('a', 'ab', '', 'b'), 'aab')]
        patterns.append(patterns[2])
        probe = build(patterns)
        for n in range(7):
            for bits in product('ab', repeat=n):
                word = ''.join(bits)
                table = probe(word)
                counts = [direct(p, word) for p in patterns]
                self.assertEqual(table == (('', ''),), not any(counts))
                self.assertEqual(compose(table, table), (('', ''),))
                for d in range(1, 4):
                    expected = sum(z for z, (_, cuts) in zip(counts, patterns) if len(cuts) <= d)
                    self.assertEqual(evaluate(table, d), expected)

    def test_exponential(self):
        probe = build([], multiplicities={'a': 2, 'b': 1})
        for n in range(6):
            for bits in product('ab', repeat=n):
                table = probe(bits)
                expected = 2**bits.count('a')
                self.assertEqual(evaluate(table), expected)
                self.assertEqual(evaluate(table, max(1, n)), expected)
                self.assertEqual(evaluate(table, max(0, n-1)), 0)
                self.assertEqual(compose(table, table), (('', ''),))

    def test_flags(self):
        probe = build([(('ab', 'a', 'ab'), 'ab')])
        table = probe('abab')
        self.assertEqual(evaluate(table, 2), 2)
        # The two starts and two ends form four potential pairs.
        self.assertEqual(sum(u != w for u, w in table), 16)
        self.assertEqual(probe('bbaa'), (('', ''),))


if __name__ == '__main__':
    unittest.main()

"""Independent finite checks for research/words/rope_station.md. No geometry engine."""
from collections import Counter
from itertools import combinations, permutations, product
import unittest


PAIRS = (
    ("abcde", "cabCdAeDBE", "cdeabDECBAedED",
     {"ae", "ce", "cd", "bd"}, {"ab", "cd", "ce", "de"},
     168, [60, 108], [620, 892]),
    ("abcdef", "cadbCeAfBEDF", "cdabCDefBAEF",
     {"af", "cf", "ce", "de", "bd"}, {"ab", "ce", "cf", "de", "df"},
     960, [288, 672], [816, 816]),
)


def project(word, keep):
    stack = []
    for c in word:
        if c.lower() not in keep:
            continue
        if stack and stack[-1] == c.swapcase():
            stack.pop()
        else:
            stack.append(c)
    return "".join(stack)


def subsets(labels):
    for n in range(len(labels) + 1):
        for subset in combinations(labels, n):
            yield "".join(subset)


def orders(labels, word):
    # Independently project at every candidate order, including the empty suffix.
    out = set()
    timing = Counter()
    for p in permutations(labels + "!"):
        gate = p.index("!")
        if gate == len(labels) or project(word, p[gate + 1:]):
            continue
        out.add(p)
        for i, label in enumerate(p):
            if label != "!":
                timing[label, gate, i] += 1
    return out, timing


def component_sizes(play):
    todo = set(play)
    sizes = []
    while todo:
        queue = [todo.pop()]
        for p in queue:
            for i in range(1, len(p)):
                alt = p[:i-1] + (p[i], p[i-1]) + p[i+1:]
                if alt in todo:
                    todo.remove(alt)
                    queue.append(alt)
        sizes.append(len(queue))
    return sorted(sizes)


def complexes(n, flag):
    # All vertices are present. Extend smaller faces in cardinality order.
    by_size = sorted(range(1, 1 << n), key=int.bit_count)
    choices = [m for m in by_size if m.bit_count() > 1]
    active = {0} | {1 << i for i in range(n)}

    def extend(k):
        if k == len(choices):
            yield frozenset(active)
            return
        face = choices[k]
        possible = all(face ^ (1 << i) in active for i in range(n) if face >> i & 1)
        if not possible or not flag or face.bit_count() == 2:
            yield from extend(k+1)
        if possible:
            active.add(face)
            yield from extend(k+1)
            active.remove(face)

    yield from extend(0)


def compare_classes(n, flag):
    tables = [[sum(1 << p[i] for i in range(n) if m >> i & 1)
               for m in range(1 << n)] for p in permutations(range(n))]
    timing = {}
    count = 0
    for faces in complexes(n, flag):
        count += 1
        profile = [[0] * (n+1) for _ in range(n)]
        for mask in faces:
            for i in range(n):
                if mask >> i & 1:
                    profile[i][mask.bit_count()] += 1
        key = tuple(sorted(map(tuple, profile)))
        code = min(sum(1 << row[m] for m in faces) for row in tables)
        if timing.setdefault(key, code) != code:
            raise AssertionError("Nonisomorphic complexes with identical timing")
    return count, len(timing)


def block(letters):
    if len(letters) == 1:
        return letters
    left = block(letters[:len(letters)//2])
    right = block(letters[len(letters)//2:])
    return left + right + left[::-1].swapcase() + right[::-1].swapcase()


class RopeStationTest(unittest.TestCase):
    def test_six_peg_atlas(self):
        labels = "abcdef"
        words = ("", "caefCdAbFDEB", "bacfBDeCAdEF")
        edges = ("ab bc cd de ef", "ac bd be df ef", "ae af ce cf ef")
        groups = ([960], [288, 672], [120, 120, 720])
        for (u, v), line, sizes in zip(combinations(words, 2), edges, groups):
            projected = {s for s in subsets(labels)
                         if s and project(u, s) == project(v, s)}
            self.assertEqual(projected, set(labels) | set(line.split()))
            valid, _ = orders(labels, u + v[::-1].swapcase())
            self.assertEqual(len(valid), 960)
            self.assertEqual(component_sizes(valid), sizes)
            for w in (u, v):
                if w:
                    self.assertEqual(sorted(w), sorted(labels + labels.upper()))

    def test_two_pairs(self):
        for labels, path, split, p_edges, s_edges, n, sizes, lengths in PAIRS:
            timings = []
            self.assertEqual(len(path) + len(split), 24)
            for word, edges, groups, length in zip(
                    (path, split), (p_edges, s_edges), ([n], sizes), lengths):
                with self.subTest(word=word):
                    self.assertEqual({s for s in subsets(labels) if s and not project(word, s)},
                                     set(labels) | edges)
                    valid, timing = orders(labels, word)
                    self.assertEqual(len(valid), n)
                    self.assertEqual(component_sizes(valid), groups)
                    timings.append(timing)
                    xs = {c: 5 * (2*i + 1 - len(labels)) for i, c in enumerate(labels)}
                    run = sum(38 + 2 * abs(xs[c]) for c in word.lower())
                    self.assertEqual(run, length)
                    self.assertLess(run, 4 * 240)
            self.assertEqual(*timings)

    def test_challenge(self):
        _, path, split, *_ = PAIRS[0]
        self.assertEqual(project(path, "ae"), "")
        self.assertTrue(project(split, "ae"))
        self.assertEqual(project(split, "cde"), "cdeDECedED")
        for s in ("cd", "ce", "de"):
            self.assertFalse(project(split, s))

    def test_small_timing_obstruction(self):
        self.assertEqual([compare_classes(n, False) for n in range(1, 5)],
                         [(1, 1), (2, 2), (9, 5), (114, 20)])
        self.assertEqual(compare_classes(5, True), (1024, 34))

    def test_three_stations_three_pegs(self):
        # A partition of the stations gives the classes visible on a peg subset.
        groups = ("000", "001", "010", "011", "012")
        peg_sets = list(subsets("abc"))
        pairs = list(combinations(range(3), 2))
        mask = {g: sum(1 << k for k, (u, v) in enumerate(pairs) if g[u] == g[v])
                for g in groups}
        covers = [(i, peg_sets.index(s.replace(c, "")))
                  for i, s in enumerate(peg_sets) for c in s]
        trials = 0
        for choice in product(groups, repeat=7):
            cls = ("000",) + choice
            if any(mask[cls[i]] & ~mask[cls[j]] for i, j in covers):
                continue
            trials += 1
            words = ["".join(block(s) * int(cls[i][u])
                             for i, s in enumerate(peg_sets) if i)
                     for u in range(3)]
            for i, s in enumerate(peg_sets):
                readings = [project(w, s) for w in words]
                for u, v in pairs:
                    self.assertEqual(readings[u] == readings[v], cls[i][u] == cls[i][v])
        self.assertEqual(trials, 670)


if __name__ == "__main__":
    unittest.main()

"""Independent checks for the parity trade in gate-and-face puzzles.

Run py -B -m unittest lab.test_face_trade. Positions and labels start at
zero. Each pair is (2*i, 2*i+1), and the gate is n. Only the first family
has an extra numbered vertex x after the pairs.
"""

from collections import Counter
from itertools import combinations, permutations
from math import factorial
from operator import itemgetter
import unittest
import sys


def link(k, parity):
    """Test every numbered subset directly for membership in L."""
    first = sum(1 << (2*i) for i in range(k+1))
    second = first << 1
    x = 1 << (2*k+2)
    result = set()
    for mask in range(2*x):
        if mask & x:
            # The cone adds x over every proper subset of the first choices.
            ok = not (mask & second) and mask != (x | first)
        else:
            both = (mask & first) & ((mask & second) >> 1)
            ok = not both and (mask.bit_count() <= k or
                               (mask & second).bit_count() % 2 == parity)
        if ok:
            result.add(mask)
    return result


def sharp_link(k, parity):
    """Two glued simplices construction on the paired vertices alone."""
    d = k+1
    n = 2*d
    result = {f for f in range(1 << n) if f.bit_count() <= k}
    for choices in combinations(range(n), d):
        seconds = [i for i in choices if i % 2]
        if len({i//2 for i in choices}) == d:
            include = len(seconds) % 2 == parity
        else:
            # A nontransversal with exactly one second choice b_i has
            # retained a_i, so its omitted first choice a_j has j != i.
            include = seconds in ([1], [3])
        if include:
            result.add(sum(1 << i for i in choices))
    return result


def boundary_rank(faces, size):
    """Rank over F_2 of the boundary on faces of the given cardinality."""
    rows = {f: i for i, f in enumerate(f for f in faces if f.bit_count() == size-1)}
    pivots = {}
    for face in faces:
        if face.bit_count() != size:
            continue
        column = 0
        bits = face
        while bits:
            bit = bits & -bits
            column ^= 1 << rows[face ^ bit]
            bits ^= bit
        while column:
            leading = column.bit_length() - 1
            if leading not in pivots:
                pivots[leading] = column
                break
            column ^= pivots[leading]
    return len(pivots)


def betti(faces, dim):
    count = sum(f.bit_count() == dim+1 for f in faces)
    return count - boundary_rank(faces, dim+1) - boundary_rank(faces, dim+2)


def inverse_programs(n, faces):
    """Try all (n+1)! shortest candidates, replaying each flip.

    The endpoints differ in every bit. Any successful permutation attains
    the Hamming lower bound, and every program attaining it is a permutation.
    """
    gate = 1 << n
    for word in permutations(range(n+1)):
        state = gate
        for label in word:
            state ^= 1 << label
            if not state or (state & gate and (state ^ gate) not in faces):
                break
        else:
            yield tuple(word.index(i) for i in range(n+1))


def buckets(n, faces, watched):
    """Multiplicity of one exact placement by gate slot and earlier labels.

    Each nonempty legal prefix set permits every order before the gate by
    downward closure. Unobserved labels on each side fill the free slots
    independently. Zero entries are implicit.
    """
    mask = sum(1 << i for i in watched)
    counts = Counter((face.bit_count(), face & mask) for face in faces if face)
    for (slot, earlier), count in counts.items():
        left = slot - earlier.bit_count()
        right = n - len(watched) - left
        counts[slot, earlier] = count * factorial(left) * factorial(right)
    return counts


def total(n, faces):
    return sum(factorial(f.bit_count()) * factorial(n-f.bit_count())
               for f in faces if f)


class FaceTradeTests(unittest.TestCase):
    def test_link_and_suspension(self):
        for k in range(1, 7):
            n = 2*k+3
            for parity in (0, 1):
                faces = link(k, parity)
                self.assertIn(0, faces)
                self.assertEqual(max(map(int.bit_count, faces)), k+1)
                for f in faces:
                    bits = f
                    while bits:
                        bit = bits & -bits
                        self.assertIn(f ^ bit, faces)
                        bits ^= bit
                self.assertEqual(betti(faces, k), 1-parity, (k, parity))
                if k <= 3:
                    # Independently check the dimension shift in the whole
                    # complex: a simplex with the gate cone attached over L.
                    board = set(range(1 << n)) | {(1 << n) | f for f in faces}
                    self.assertEqual(betti(board, k+1), 1-parity, (k, parity))

    def test_exact_slots_by_replay(self):
        for k, expected in ((1, 168), (2, 9648)):
            n = 2*k+3
            links = [link(k, p) for p in (0, 1)]
            programs = [list(inverse_programs(n, faces)) for faces in links]
            self.assertEqual([len(paths) for paths in programs], [expected]*2)
            for watched in combinations(range(n), k):
                project = itemgetter(n, *watched)
                a, b = (Counter(map(project, paths)) for paths in programs)
                self.assertEqual(a, b, watched)
                # Cross-check the compression at every placement, even zeros.
                compressed = buckets(n, links[0], watched)
                for slots in permutations(range(n+1), k+1):
                    earlier = sum(1 << i for i, j in zip(watched, slots[1:])
                                  if j < slots[0])
                    self.assertEqual(a[slots], compressed[slots[0], earlier])
            first = tuple(range(0, 2*k+2, 2))
            read = itemgetter(n, *first)
            witness = (k+1, *range(k+1))
            self.assertEqual([sum(read(p) == witness for p in paths)
                              for paths in programs], [factorial(k+2), 0])

    def test_all_tracked_sets(self):
        totals = (168, 9648, 843840, 107049600, 18710092800)
        for k, expected in enumerate(totals, 1):
            n = 2*k+3
            even, odd = (link(k, p) for p in (0, 1))
            self.assertEqual((total(n, even), total(n, odd)), (expected, expected))
            for watched in combinations(range(n), k):
                self.assertEqual(buckets(n, even, watched), buckets(n, odd, watched),
                                 (k, watched))
            # One more tracked number suffices: place the first choices in
            # order at slots 0..k, followed immediately by the gate.
            first = tuple(range(0, 2*k+2, 2))
            key = (k+1, sum(1 << i for i in first))
            self.assertEqual([buckets(n, faces, first)[key] for faces in (even, odd)],
                             [factorial(k+2), 0])


class SharpTradeTests(unittest.TestCase):
    def test_paired_vertices_only(self):
        totals = (1728, 129024, 14860800, 2416780800, 525000268800)
        for k, expected in enumerate(totals, 2):
            n = 2*k+2
            for parity in (0, 1):
                faces = sharp_link(k, parity)
                self.assertEqual(max(map(int.bit_count, faces)), k+1)
                self.assertEqual(sum(f.bit_count() == k+1 for f in faces), 2**k + 2*k)
                self.assertEqual(betti(faces, k), parity, (k, parity))
                self.assertEqual(total(n, faces), expected, (k, parity))
                if k <= 3:
                    board = set(range(1 << n)) | {(1 << n) | f for f in faces}
                    self.assertEqual(betti(board, k+1), parity, (k, parity))

    def test_sharp_joint_laws(self):
        for k in range(2, 6):
            n = 2*k+2
            even, odd = (sharp_link(k, p) for p in (0, 1))
            for watched in combinations(range(n), k):
                self.assertEqual(buckets(n, even, watched), buckets(n, odd, watched),
                                 (k, watched))
            first = tuple(range(0, n, 2))
            key = (k+1, sum(1 << i for i in first))
            self.assertEqual([buckets(n, faces, first)[key] for faces in (even, odd)],
                             [factorial(k+1), 0])

    def test_sharp_replay(self):
        k, n = 2, 6
        programs = [list(inverse_programs(n, sharp_link(k, p))) for p in (0, 1)]
        self.assertEqual([len(paths) for paths in programs], [1728, 1728])
        for watched in combinations(range(n), k):
            project = itemgetter(n, *watched)
            a, b = (Counter(map(project, paths)) for paths in programs)
            self.assertEqual(a, b, watched)
        witness = itemgetter(n, 0, 2, 4)
        self.assertEqual([sum(witness(p) == (3, 0, 1, 2) for p in paths)
                          for paths in programs], [6, 0])


class GeneratedTradeTests(unittest.TestCase):
    def test_full_seven_switch_lifts(self):
        if __package__:
            from .face_gate import tight, face_lift
        else:
            from face_gate import tight, face_lift
        for p in (0, 1):
            data = tight(2, p)
            histogram = Counter()
            for slots in inverse_programs(6, sharp_link(2, p)):
                route = [[7]]
                for i in range(7):
                    route.append(sorted(set(route[-1]) ^ {slots.index(i)+1}))
                bank = face_lift.compile_bank({**data, "route": route})
                self.assertEqual((bank["bars"], len(bank["plates"])), (23, 29))
                moves = face_lift.triangle.lift(bank)["moves"]
                active = {7}
                seen = [sorted(active)]
                for m in moves:
                    if m.get("bar", 8) <= 7:
                        key = m["bar"]
                        self.assertEqual(m["height"], 0 if key in active else 24)
                        active ^= {key}
                        seen.append(sorted(active))
                self.assertEqual(seen, route)
                histogram[len(moves)] += 1
                if not FULL:
                    break
            if FULL:
                self.assertEqual((sum(histogram.values()), min(histogram), max(histogram)),
                                 (1728, 44, 76))

    def test_complete_visible_rules_and_example_lift(self):
        if __package__:
            from . import face_gate
        else:
            import face_gate
        for k in range(1, 5):
            for p in (0, 1):
                for generate, oracle in ((face_gate.trade, link),
                                         (face_gate.tight, sharp_link if k > 1 else link)):
                    data = generate(k, p)
                    gate = data["vertices"]
                    self.assertTrue(all(gate in f for f in data["forbidden"]))
                    blocked = [sum(1 << (i-1) for i in f if i != gate)
                               for f in data["forbidden"]]
                    found = {s for s in range(1 << (gate-1))
                             if all(s & b != b for b in blocked)}
                    self.assertEqual(found, oracle(k, p))
                    bank = face_gate.face_lift.compile_bank(data)
                    moves = face_gate.face_lift.triangle.lift(bank)["moves"]
                    self.assertEqual(sum(m.get("bar", gate+1) <= gate for m in moves), gate)


FULL = False
if __name__ == "__main__":
    if "--full" in sys.argv:
        sys.argv.remove("--full")
        FULL = True
    unittest.main()

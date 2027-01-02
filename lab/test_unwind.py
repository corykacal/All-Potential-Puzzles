"""Tests of unwind.py against the definitions, on complete poses and on all short plays.

The brute force never looks at letters. It lists every legal play up to a length, joins two plays
when one exchange of two steps (all four poses legal) or one deletion of a step and its reverse
turns one into the other, and takes connected classes.
"""

import random
import unittest
from itertools import product

if __package__:
    from . import unwind as U
else:
    import unwind as U


def random_machine(rng, bars=(2, 4), places=(2, 4)):
    sizes = [rng.randint(*places) for _ in range(rng.randint(*bars))]
    allowed = {}
    for j in range(len(sizes)):
        for i in range(j):
            if rng.random() < 0.8:
                keep = rng.uniform(0.55, 0.97)
                cells = product(range(sizes[i]), range(sizes[j]))
                allowed[i, j] = {c for c in cells if rng.random() < keep}
    return U.Machine(sizes, allowed)


def ring_machine(rng):
    """Two bars with a hole in their map, sometimes with a third bar of two places."""
    n, k = rng.randint(3, 4), rng.randint(3, 4)
    hole = rng.randint(1, n - 2), rng.randint(1, k - 2)
    cells = {c for c in product(range(n), range(k)) if c != hole and (
        rng.random() < 0.9 or max(abs(c[0] - hole[0]), abs(c[1] - hole[1])) <= 1)}
    sizes, allowed = [n, k], {(0, 1): cells}
    if rng.random() < 0.4:
        sizes.append(2)
        for i in (0, 1):
            allowed[i, 2] = {c for c in product(range(sizes[i]), range(2)) if rng.random() < 0.75}
    return U.Machine(sizes, allowed)


def legal(machine, pose):
    """Legality asked pair by pair, without the table lookup of `Machine.legal`."""
    n = len(pose)
    return all(machine.fits(i, pose[i], j, pose[j]) for i in range(n) for j in range(n) if i != j)


def moves(machine, pose):
    out = []
    for i, x in enumerate(pose):
        for y in (x - 1, x + 1):
            if 0 <= y < machine.sizes[i]:
                q = pose[:i] + (y,) + pose[i + 1:]
                if legal(machine, q):
                    out.append(q)
    return out


def routes(machine, start, longest, most=None):
    """All plays from `start` as tuples of poses."""
    layer, out = [(start,)], [(start,)]
    for _ in range(longest):
        layer = [r + (q,) for r in layer for q in moves(machine, r[-1])]
        out += layer
        if most and len(out) > most:
            return None
    return out


def changes(machine, route):
    """Plays reached by one exchange or one deletion, by looking at poses alone."""
    for k in range(1, len(route) - 1):
        p, q, r = route[k - 1:k + 2]
        if p == r:
            yield route[:k] + route[k + 2:]
        elif sum(a != b for a, b in zip(p, r)) == 2:
            s = tuple(a + c - b for a, b, c in zip(p, q, r))
            if legal(machine, s):
                yield route[:k] + (s,) + route[k + 1:]


def classes(nodes, near):
    root = {n: n for n in nodes}

    def find(n):
        while root[n] != n:
            root[n] = root[root[n]]
            n = root[n]
        return n

    for n in nodes:
        for m in near(n):
            if m in root:
                root[find(n)] = find(m)
    out = {}
    for n in nodes:
        out.setdefault(find(n), []).append(n)
    return list(out.values())


def steps(route):
    out = []
    for p, q in zip(route, route[1:]):
        (i,) = [k for k in range(len(p)) if p[k] != q[k]]
        out.append((i, min(p[i], q[i]), q[i] - p[i]))
    return out


def count(machine, play, pattern):
    """Signed number of ways to find a pattern of gaps among the steps, up to exchanges."""
    if not play:
        return int(not pattern)
    gap, up = play[0][:2], play[0][2]
    total = count(machine, play[1:], pattern)
    for k, g in enumerate(pattern):
        if g == gap:
            return total + up * count(machine, play[1:], pattern[:k] + pattern[k + 1:])
        if not machine.independent(gap, g):
            break
    return total


def plain(machine, pattern):
    """No gap of the pattern can reach an equal one further on."""
    return all(a != b or any(not machine.independent(a, h) for h in pattern[k + 1:m])
               for m, b in enumerate(pattern) for k, a in enumerate(pattern[:m]))


class Unwinding(unittest.TestCase):
    def test_locality(self):
        """Whether two steps may be exchanged depends on the two gaps alone."""
        rng, seen = random.Random(1), 0
        for _ in range(80):
            m = random_machine(rng)
            for p in m.poses():
                for q in moves(m, p):
                    for r in moves(m, q):
                        a, b = steps((p, q, r))
                        if a[0] != b[0]:
                            s = tuple(x + z - y for x, y, z in zip(p, q, r))
                            self.assertEqual(legal(m, s), m.independent(a[:2], b[:2]))
                            seen += 1
        self.assertGreater(seen, 5000)

    def test_all_short_plays(self):
        """The classes of all short plays are the classes of the stacks, and unwinding is shortest."""
        rng, machines, plays, stay = random.Random(2), 0, 0, 0
        while machines < 90:
            ring = machines % 2
            m = ring_machine(rng) if ring else random_machine(rng, places=(2, 3))
            poses = m.poses()
            if not poses:
                continue
            start = rng.choice(poses)
            nodes = routes(m, start, 8 if ring else 6, 2500)
            if nodes is None or len(nodes) < 20:
                continue
            machines += 1
            plays += len(nodes)
            keys = {}
            for group in classes(nodes, lambda r: changes(m, r)):
                short = min(map(len, group)) - 1
                found = set()
                for route in group:
                    play = steps(route)
                    done = U.unwind(m, play)
                    self.assertEqual(len(done), short)
                    self.assertEqual(m.play(start, done), route[-1])
                    s = U.stacks(m, play)
                    found.add(s.key())
                    self.assertEqual(s.key(), U.stacks(m, done).key())
                    back = s.read()
                    self.assertEqual(len(back), short)
                    self.assertEqual(m.play(start, back), route[-1])
                self.assertEqual(len(found), 1)
                key = found.pop()
                self.assertNotIn(key, keys)
                keys[key] = short
                closed = group[0][-1] == start
                self.assertEqual(closed and short == 0, not any(key))
                stay += closed and short > 0
        self.assertGreater(plays, 30000)
        self.assertGreater(stay, 20)

    def test_reverse_and_repeat(self):
        """All closed plays up to length 8 with any start, joined by deformation and by moving the
        first step to the end."""
        rng, machines, checked = random.Random(3), 0, 0
        while machines < 25:
            m = ring_machine(rng)
            found = [routes(m, p, 8, 2500) for p in m.poses()]
            if None in found:
                continue
            machines += 1
            nodes = [r for plays in found for r in plays if r[-1] == r[0]]
            turn = lambda r: [r[1:] + (r[1],)] if len(r) > 1 else []
            for group in classes(nodes, lambda r: [*changes(m, r), *turn(r)]):
                nothing = any(len(r) == 1 for r in group)
                members = set(group)
                for r in group:
                    self.assertEqual(U.shrinks(m, steps(r)), nothing)
                    if not nothing:
                        self.assertNotIn(r[::-1], members)
                        checked += 1
                if not nothing:
                    for n in (2, 3, 5):
                        self.assertFalse(U.shrinks(m, steps(group[0]) * n))
        self.assertGreater(checked, 200)

    def test_pattern_counts(self):
        """Signed pattern counts do not change under deformation, and some count tells each closed
        play that stays from no play."""
        rng, tested = random.Random(4), 0
        while tested < 300:
            m = random_machine(rng, bars=(2, 3), places=(2, 3))
            poses, gaps = m.poses(), m.gaps()
            if len(poses) < 4:
                continue
            start = rng.choice(poses)
            nodes = routes(m, start, 6, 1500)
            if nodes is None or len(nodes) < 20:
                continue
            short = [t for n in (1, 2, 3) for t in product(gaps, repeat=n) if plain(m, t)]
            groups = classes(nodes, lambda r: changes(m, r))
            for group in rng.sample(groups, min(8, len(groups))):
                one, two = steps(group[0]), steps(rng.choice(group))
                for t in rng.sample(short, min(30, len(short))):
                    self.assertEqual(count(m, one, t), count(m, two, t))
                done = U.unwind(m, one)
                # the longest pattern: the gaps of the unwound play, equal neighbours joined
                runs = []
                for s in done:
                    if not runs or runs[-1] != s[:2]:
                        runs.append(s[:2])
                if done and plain(m, tuple(runs)):
                    self.assertNotEqual(count(m, one, tuple(runs)), 0)
                tested += 1

    def test_long_plays(self):
        """The two procedures agree on long random plays, and each step touches few stacks."""
        rng = random.Random(5)
        for k in range(40):
            m = ring_machine(rng) if k % 2 else random_machine(rng, bars=(3, 5), places=(3, 5))
            poses = m.poses()
            if not poses:
                continue
            p = start = rng.choice(poses)
            play = []
            for _ in range(1500):
                options = m.steps(p)
                if not options:
                    break
                s, p = rng.choice(options)
                play.append(s)
            s = U.stacks(m, play)
            self.assertLessEqual(s.touched, len(play) * len(m.gaps()))
            done = U.unwind(m, play)
            back = s.read()
            self.assertEqual(len(done), len(back))
            self.assertEqual(U.stacks(m, done).key(), s.key())
            self.assertEqual(U.stacks(m, back).key(), s.key())
            self.assertEqual(m.play(start, done), p)
            self.assertEqual(m.play(start, back), p)
            self.assertTrue(U.same_kind(m, play, done))
            quick = U.Ranges(m, start)
            for step in play:
                quick.feed(step)
            self.assertEqual(len(quick.row()), len(done))
            self.assertEqual(m.play(start, quick.row()), p)
            self.assertEqual(U.stacks(m, quick.row()).key(), s.key())
            self.assertLessEqual(quick.looks, len(play) * (len(m.sizes) - 1))

    def test_every_pair_is_needed(self):
        """Three straight runs of n steps ask about every one of n times n pairs of gaps."""
        for n in (1, 2, 5, 9):
            m = U.Machine([n + 1, n + 1])
            up = lambda i: [(i, g, 1) for g in range(n)]
            play = up(0) + up(1) + U.backwards(up(0))
            self.assertEqual(U.unwind(m, play), up(1))
            self.assertEqual(m.asked, n * n)
            for x, y in product(range(n), range(1, n)):
                cells = set(product(range(n + 1), repeat=2)) - {(x, y)}
                w = U.Machine([n + 1, n + 1], {(0, 1): cells})
                self.assertEqual(w.play((0, 0), play), (0, n))
                self.assertEqual(len(U.unwind(w, play)), n + 2 * (x + 1))

    def test_examples_of_the_note(self):
        m = U.example()
        play = [(0, 0, 1), (1, 0, 1), (0, 1, 1), (0, 1, -1), (1, 1, 1), (0, 0, -1), (1, 1, -1), (1, 0, -1)]
        self.assertEqual(m.play((0, 0), play), (0, 0))
        self.assertEqual(U.unwind(m, play), [])
        self.assertFalse(m.independent((0, 1), (1, 1)))
        self.assertTrue(m.independent((0, 0), (1, 1)))


if __name__ == "__main__":
    unittest.main()

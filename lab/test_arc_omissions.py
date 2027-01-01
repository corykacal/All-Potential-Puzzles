"""Blind ring scripts and independent omission checks. See arc_omissions.md."""
from itertools import combinations, product
from unittest import TestCase, main


def plan(p, q, r, k):
    """Zero-based arc starts, in order."""
    if any(type(i) is not int for i in (p, q, r, k)) or not (
            1 <= q <= p and r >= 1 and k >= 0):
        raise ValueError("Expected integer 1 <= q <= p, r >= 1, k >= 0")
    return tuple(i*q % p for i in range((p*(r+k)+q-1)//q))


def survives(start, script, k, apply, goal):
    # Extra omissions can change an outcome in either direction.
    for d in range(min(k, len(script))+1):
        for deleted in combinations(range(len(script)), d):
            state = start
            for i, a in enumerate(script):
                if i not in deleted:
                    state = apply(state, a)
            if state != goal:
                return False
    return True


def ring(start, q, script, k):
    def apply(row, a):
        return tuple(max(0, x - ((i-a) % len(row) < q))
                     for i, x in enumerate(row))
    return survives(start, script, k, apply, (0,)*len(start))


class ArcTests(TestCase):
    def test_ring(self):
        self.assertEqual(plan(7, 3, 2, 1), (0, 3, 6, 2, 5, 1, 4))
        for p in range(1, 5):
            for q, r, k in product(range(1, p+1), (1, 2), range(3)):
                script = plan(p, q, r, k)
                self.assertEqual(plan(p, q, r, k+1)[:len(script)], script)
                self.assertTrue(ring((r,)*p, q, script, k))
                if len(script) <= 6:
                    for start in product(range(r+1), repeat=p):
                        self.assertTrue(ring(start, q, script, k))
                    for short in product(range(p), repeat=len(script)-1):
                        self.assertFalse(ring((r,)*p, q, short, k))
        for k in range(4):
            self.assertTrue(ring((2,)*7, 3, plan(7, 3, 2, k), k))
        with self.assertRaises(ValueError):
            plan(1, 2, 1, 0)

    def test_acyclic(self):
        tables = [(i, j, 2) for i, j in product(range(3), (1, 2))]
        for moves in product(tables, repeat=2):
            active = [{a for a in (0, 1) if moves[a][i] != i}
                      for i in (0, 1)]
            if not all(active):
                continue
            common = active[0] & active[1]
            # With two buttons one covering both, or both mandatory.
            block = tuple(sorted(common))[:1] if common else (0, 1)

            def wins(s, k):
                return all(survives(i, s, k, lambda x, a: moves[a][x], 2)
                           for i in range(3))

            for k in range(3):
                self.assertTrue(wins(block*(k+2), k))
                for size in range(len(block)*(k+1)):
                    self.assertFalse(any(wins(s, k)
                                         for s in product(range(2), repeat=size)))

    def test_cycle(self):
        def move(x, a):
            if x == 2:
                return 2
            return 1-x if a == 'S' else (2 if x == 0 else x)
        for k in range(3):
            for x in (0, 1):
                self.assertTrue(survives(x, 'ASA'*(k+1), k, move, 2))
            for n in range(2*(k+1)):
                for script in product('AS', repeat=n):
                    self.assertFalse(survives(1, script, k, move, 2))


if __name__ == '__main__':
    main()

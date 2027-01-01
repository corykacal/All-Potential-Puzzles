"""Direct deletion, independent ordering and CAD checks for blind staircases."""
from itertools import combinations, product
from unittest import TestCase, main

if __package__:
    from .tilt_chain import shortest, periodic, cage, source, chambers
    from .test_tilt_solid import read_board
else:
    from tilt_chain import shortest, periodic, cage, source, chambers
    from test_tilt_solid import read_board


def survives(tracks, script, k):
    for missing in combinations(range(len(script)), min(k, len(script))):
        for w in tracks:
            kept = (c for i, c in enumerate(script) if i not in missing)
            if not all(c in kept for c in w):
                return False
    return True


class ChainTests(TestCase):
    def test_minimum(self):
        for tracks in [('X',), ('XX',), ('XY', 'YX'), ('XX', 'YY'),
                       ('XYX', 'YY'), ('XYZ',), ('XYZ', 'ZYX')]:
            for k in range(2):
                result = shortest(tracks, k)
                self.assertTrue(survives(tracks, result, k))
                # Inserting a letter can never hurt, so check just one level.
                letters = sorted(set(''.join(tracks)))
                self.assertFalse(any(survives(tracks, s, k)
                                     for s in product(letters, repeat=len(result)-1)))

    def test_periodic(self):
        for n in range(1, 6):
            for w in map(''.join, product('XYZ', repeat=n)):
                b, script = periodic(w, 2)
                self.assertEqual(len(script), b+2*len(set(w)))
                self.assertTrue(survives([w], script, 2))
                costs = [len(shortest([w], k))-len(set(w))*k for k in range(3)]
                self.assertEqual(costs, sorted(costs))
                self.assertLessEqual(costs[-1], b)
        self.assertEqual(periodic("XYZXZYX", 0)[0], 9)
        self.assertEqual([len(shortest(["XYZXZYX"], k)) for k in range(4)],
                         [7, 11, 15, 18])

    def test_switch(self):
        for r in range(1, 5):
            track = 'Z'+'XY'*r+'Z'
            for k in range(5):
                script = cage(r, k)
                self.assertEqual(len(script), len(track)+3*k+min(k, r-1))
                self.assertEqual(len(shortest([track], k)), len(script))
                self.assertEqual(periodic(track, k)[0], 3*r+1)
                if k <= 3:
                    self.assertTrue(survives([track], script, k))

    def test_rooms(self):
        tracks = ['ZXYXYXYXYZ', 'ZYX']
        rooms, links, _ = read_board(source(tracks))
        self.assertEqual(len(rooms), 15)
        self.assertEqual(len(links), 13)
        moves = {(a, 'XYZ'[j]): b for a, b in links for j in range(3)
                 if a[j] < b[j]}
        script = shortest(tracks, 2)
        for missing in combinations(range(len(script)), 2):
            for start in rooms:
                p = start
                for i, c in enumerate(script):
                    if i not in missing:
                        p = moves.get((p, c), p)
                self.assertEqual(p, (4, 4, 2) if start[0] <= 4 else (7, 1, 1))
        for i in range(6):
            self.assertIn(f'plate {i}.', source(tracks, plate=i))
        for w in ['', 'XX', 'Xy']:
            with self.assertRaises(ValueError):
                chambers([w])
        with self.assertRaises(ValueError):
            shortest(['X'], -1)


if __name__ == '__main__':
    main()

"""Checks of lab/ball_card.py. Run: py -3 -B -m unittest lab.test_ball_card"""
import tempfile
import unittest
from pathlib import Path

from lab import ball_card as bc

SIZES = [dict(n=5), dict(n=6), dict(n=6, ball=12.5), dict(n=7), dict(n=8), dict(n=8, closed=True),
         dict(n=9, ball=6.35, closed=True), dict(n=10, ball=6.35), dict(n=12, ball=5)]


def some_moves(b):
    return {(i, (3 * i + 2) % b.n) for i in range(b.nu) if (3 * i + 2) % b.n != i} | {(0, b.n - 1), (b.nu - 1, 0)}


def closed_surface(T):
    """Every directed edge occurs once, and so does its reverse. Returns six times the volume."""
    edges = set()
    for t in T:
        for k in range(3):
            e = (t[k], t[(k + 1) % 3])
            if e[0] == e[1] or e in edges:
                raise AssertionError("an edge is used twice")
            edges.add(e)
    if any((q, p) not in edges for p, q in edges):
        raise AssertionError("an open edge")
    return sum(a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
               + a[2] * (b[0] * c[1] - b[1] * c[0]) for a, b, c in T)


class Meshes(unittest.TestCase):
    def test_every_part_is_a_closed_surface(self):
        for size in SIZES:
            b = bc.Box(**size)
            for name, T in bc.parts(b, some_moves(b)).items():
                with self.subTest(size=size, part=name):
                    self.assertGreater(closed_surface(T), 0)
                    self.assertEqual(min(p[2] for t in T for p in t), 0)

    def test_files(self):
        b = bc.Box()
        moves = some_moves(b)
        with tempfile.TemporaryDirectory() as folder:
            made = bc.write(b, moves, folder)
            self.assertEqual(sorted(p.name for p in made), ["card.stl", "card.svg", "key.stl", "lid.stl", "tray.stl"])
            self.assertEqual(sorted(p.name for p in Path(folder).iterdir()), sorted(p.name for p in made))
            first = {p.name: p.read_bytes() for p in made}
            self.assertEqual(first, {p.name: p.read_bytes() for p in bc.write(b, moves, folder)})
        self.assertEqual(first["card.svg"].count(b"<circle"), len(moves))

    def test_nothing_is_written_into_the_repository(self):
        with self.assertRaises(ValueError):
            bc.write(bc.Box(), set(), bc.ROOT / "lab" / "somewhere")
        self.assertFalse((bc.ROOT / "lab" / "somewhere").exists())

    def test_a_box_larger_than_the_bed_is_refused(self):
        with tempfile.TemporaryDirectory() as folder:
            with self.assertRaises(ValueError):
                bc.write(bc.Box(10, 8), set(), folder)
            self.assertEqual(list(Path(folder).iterdir()), [])


if __name__ == "__main__":
    unittest.main()

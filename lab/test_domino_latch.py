"""py -3 -B -m unittest lab.test_domino_latch      needs numpy and manifold3d"""
import struct
import tempfile
import unittest
from pathlib import Path

try:
    import numpy as np
    from lab import domino_latch as dl
except ImportError as missing:
    raise unittest.SkipTest(f"{missing.name} is not installed")


def read(path):
    data = path.read_bytes()
    count = struct.unpack_from("<I", data, 80)[0]
    assert len(data) == 84 + 50 * count
    kind = np.dtype([("n", "<f4", 3), ("t", "<f4", (3, 3)), ("a", "<u2")])
    return np.frombuffer(data, kind, count, 84)["t"]


class DominoLatch(unittest.TestCase):
    def test_sizes_that_pass(self):
        for cell, gap in ((12, 0.35), (12, 0.2), (12, 0.4), (10, 0.33), (15, 0.5), (30, 1.0)):
            with self.subTest(cell=cell, gap=gap):
                r = dl.check(dl.Latch(cell, gap))
                self.assertEqual(len(r["moves"]), 7)
                self.assertNotIn(((1, 0), (0, 0)), r["moves"])
                self.assertGreaterEqual(r["block"]["closed"], cell - 3 * gap - 0.01)

    def test_sizes_that_are_refused(self):
        for cell, gap in ((9, 0.3), (12, 0.1), (12, 0.5)):
            with self.assertRaises(ValueError):
                dl.Latch(cell, gap)

    def test_broken_latches_are_found(self):
        c = 12
        short = dl.Latch()              # a pawl that stays behind the bolt blocks nothing
        short.pawl = short.pawl.trim_by_plane([0, 1, 0], c + 0.5)
        with self.assertRaises(AssertionError):
            dl.check_replay(short)
        with self.assertRaises(AssertionError):
            dl.check_block(short)
        low = dl.Latch()                # a button that is too short never frees the bolt
        low.button = low.button.trim_by_plane([0, 0, -1], 5)
        with self.assertRaises(AssertionError):
            dl.check_replay(low)
        tight = dl.Latch()              # a post in the shaft stops the fall
        tight.body += dl.box((0, 1.5 * c, 0), (1, 2 * c, 3))
        with self.assertRaises(AssertionError):
            dl.check_moves(tight)
        slim = dl.Latch()               # a pawl with much air turns too far
        slim.pawl = slim.pawl.scale([0.8, 0.8, 1]).translate([1.2, 2.4, 0])
        with self.assertRaises(AssertionError):
            dl.check_pawl(slim)
        knob = dl.Latch()               # a knob that fills its slot
        knob.bolt += dl.box((1.5 * c - 4.4, -6, 2.2), (1.5 * c + 4.4, 1, 9))
        with self.assertRaises(AssertionError):
            dl.check_knobs(knob)
        with self.assertRaises(AssertionError):
            dl.closed(dl.soup(slim.pawl)[1:])

    def test_files(self):
        latch = dl.Latch()
        with self.assertRaises(ValueError):
            dl.write(latch, dl.ROOT / "lab")
        with tempfile.TemporaryDirectory() as folder:
            files = dl.write(latch, folder)
            self.assertEqual(len(files), 5)
            for path, name in zip(files, dl.NAMES):
                tri = read(path)
                self.assertAlmostEqual(dl.closed(tri), latch.parts()[name].volume(), delta=0.1)
                self.assertGreaterEqual(float(tri[:, :, 2].min()), -1e-4)
                self.assertEqual(path.read_bytes(), dl.stl(dl.Latch().for_printing()[name]))
        self.assertLessEqual(max(dl.plate(latch).bounding_box()[3:5]), dl.BED)


if __name__ == "__main__":
    unittest.main()

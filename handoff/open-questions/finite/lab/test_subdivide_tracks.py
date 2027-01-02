"""Checks for lab/subdivide_tracks.py and the note research/boards/subdivision_invariance.md.

Run `python3 -B -m unittest lab/test_subdivide_tracks.py -v` from the repository.
"""
import itertools
import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import subdivide_tracks as st  # noqa: E402


def turns(top, most):
    """All strict tracks with an even number of turns, straight one included."""
    def grow(t):
        if len(t) % 2 == 0:
            yield "".join(map(str, t))
        if len(t) == most:
            return
        last = t[-1] if t else 0
        for x in (range(last + 1, top) if len(t) % 2 == 0 else range(1, last)):
            yield from grow(t + [x])
    return list(grow([]))


def by_listing(sources, rivals, top, commands, length, first=False):
    """Every record up to a length, played one by one with a plain recursion on positions."""
    def ends(g, record):
        def go(v, k):
            if k == len(record):
                return v == g.goal
            c = record[k]
            if c == "U":
                return any(go(w, k + 1) for w in g.up[v])
            if c == "D":
                return any(go(w, k + 1) for w in g.down[v])
            return bool(g.up[v] if c == "u" else g.down[v]) and go(v, k + 1)
        return go(g.start, 0)
    for n in range(length + 1):
        for record in itertools.product(commands, repeat=n):
            h, ok = 0, True
            for k, c in enumerate(record):
                h += {"U": 1, "D": -1}.get(c, 0)
                inside = 0 < h < top
                ok &= 0 <= h <= top and (not first or inside or k == n - 1)
            if ok and h == top and all(ends(g, record) for g in sources) and \
                    not any(ends(g, record) for g in rivals):
                return "".join(record)
    return None


class Invariance(unittest.TestCase):
    def test_all_small_stacks(self):
        """Ordinary, peeked, first-arrival and really cut records agree, and so does the map."""
        rng = random.Random(7)
        for top, most, size, sample in ((3, 6, 2, None), (4, 4, 2, 250), (4, 6, 3, 60),
                                        (5, 4, 2, 120)):
            names = turns(top, most)
            cases = [(s, t) for s in itertools.combinations(names, size) for t in names]
            if sample:
                cases = rng.sample(cases, sample)
            for names_s, name in cases:
                good = [st.track(s, top) for s in names_s]
                bad = st.track(name, top)
                plain = st.record_against(good, [bad], top)
                self.assertEqual(plain is None,
                                 st.record_against(good, [bad], top, "UD", True) is None)
                self.assertEqual(plain is None,
                                 st.record_against(good, [bad], top, "UDud") is None)
                w = [rng.randint(1, 3) for _ in range(top)]
                self.assertEqual(plain is None, st.record_against(
                    [g.cut(w) for g in good], [bad.cut(w)], sum(w)) is None)
                kind, value = st.map_or_record(good, bad)
                self.assertEqual(plain is None, kind == "map")
                joint = st.product(good)
                if kind == "map":
                    self.assertTrue(st.is_map(joint, bad, value))
                else:
                    self.assertTrue(all(g.solves(value) for g in good))
                    self.assertFalse(bad.solves(value))
                    per = {}
                    for h in bad.height.values():
                        per[h] = per.get(h, 0) + 1
                    bound = sum(per[h] for h in joint.height.values()) + len(joint.height) - 1
                    self.assertLessEqual(len(value), bound)

    def test_search_against_listing(self):
        names = turns(3, 4)
        for s in itertools.combinations(names, 2):
            for t in names:
                good, bad = [st.track(x, 3) for x in s], [st.track(t, 3)]
                for commands, first, length in (("UD", False, 11), ("UD", True, 13)):
                    found = st.record_against(good, bad, 3, commands, first)
                    listed = by_listing(good, bad, 3, commands, length, first)
                    if found is None or len(found) > length:
                        self.assertIsNone(listed)
                    else:
                        self.assertEqual(len(found), len(listed))


class Limits(unittest.TestCase):
    def test_closed_loop(self):
        source, target = st.loop_example()
        self.assertIsNone(st.record_against([source], [target], 4))
        self.assertIsNone(by_listing([source], [target], 4, "UD", 14))
        self.assertEqual(st.record_against([source], [target], 4, "UDud"), "UUuDUUU")
        self.assertEqual(by_listing([source], [target], 4, "UDud", 7), "UUuDUUU")
        for w in itertools.product((1, 2, 3), repeat=4):
            found = st.record_against([source.cut(w)], [target.cut(w)], sum(w))
            self.assertEqual(found is None, w[2] == 1)

    def test_two_rivals(self):
        good = [st.track("3121", 4), st.track("3231", 4)]
        bad = [st.track("3131", 4), st.track("323121", 4)]
        self.assertIsNone(st.record_against(good, bad, 4, first=True))
        self.assertIsNotNone(st.record_against(good, bad, 4))
        self.assertIsNotNone(st.record_against(good, bad, 4, "UDud", True))
        for b in bad:
            self.assertIsNotNone(st.record_against(good, [b], 4, first=True))
        for w in itertools.product((1, 2), repeat=4):
            found = st.record_against([g.cut(w) for g in good], [b.cut(w) for b in bad],
                                      sum(w), first=True)
            self.assertEqual(found is not None, w[0] > 1 and w[3] > 1)


if __name__ == "__main__":
    unittest.main()

"""Labelled replays and strand support tests for research/words/clasp_power.md."""
import unittest
from itertools import product
from math import comb

if __package__:
    from .test_band_loops import Replay, cross, endpoint
    from .test_band_locked import bands, read
    from .test_band_width import WidthReplay
else:
    from test_band_loops import Replay, cross, endpoint
    from test_band_locked import bands, read
    from test_band_width import WidthReplay


def twist(left, right, n):
    assert n != 0
    w = []
    for i in range(abs(n)):
        if i % 2:
            w.extend(cross(right, left, n > 0))
        else:
            w.extend(cross(left, right, n > 0))
    return w


def upper_then_lower(groups, u, v):
    """Half-turn exponents, allowing the bands to change sides."""
    a, p, q, b = groups
    i, j = (q, p) if u % 2 else (p, q)
    c, d = (b, a) if v % 2 else (a, b)

    def passes(x, y, l, r):
        return cross(x, y, False) + cross(l, r)

    k, t = twist(p, q, u), twist(a, b, v)
    h = passes(a, i, j, b) + t + passes(c, i, j, d)[::-1]
    g = passes(a, p, q, b) + t + passes(c, p, q, d)[::-1]
    return k + h + k[::-1] + g[::-1]


class Sweep(Replay):
    flank = WidthReplay.flank

    def across(self, at, body, before, after):
        """Bring a single pass through a possibly nonpure twist."""
        assert self.word[at:at+len(body)+len(after)] == body + after
        if self.width:
            # All triangles below can also be a single Definition 21 move.
            labels = set(sum(body + after, ()))
            traveler, = labels.difference(sum(body, ()))
            passes = before + after
            assert all(x == traveler for x, _ in passes) or all(
                y == traveler for _, y in passes)
            start = endpoint(self.order, self.word[:at])
            slots = [start.index(x) for x in labels]
            assert max(slots)-min(slots)+1 == self.width == len(labels)
            assert len(before) == len(after)
            assert endpoint(start, body + after) == endpoint(start, before + body)
            self.count["collapse"] += 1
        for i in reversed(range(at, at+len(body))):
            j = i
            while set(self.word[j]).isdisjoint(self.word[j+1]):
                pair = self.word[j:j+2]
                self.change(j, pair, pair[::-1], "swap")
                j += 1
            tri = self.word[j:j+3]
            self.change(j, tri, tri[::-1], "triangle")
            for k in range(j+2, i+len(after)):
                pair = self.word[k:k+2]
                self.change(k, pair, pair[::-1], "swap")
        assert self.word[at:at+len(body)+len(after)] == before + body

    def switch_power(self, i, x, a, b, t, v):
        c, d = (b, a) if v % 2 else (a, b)
        left = cross(a, [x], False)
        right = cross([x], b)
        old = left + t + cross(c, [x], False)[::-1]
        new = right + t + cross([x], d)[::-1]
        if self.width:
            self.change(i, old, new, x)
            return
        # Elementary switch. Use positive lower twists in this schedule.
        assert v >= 2
        n = len(a)*len(b)
        tail = i + len(left) + len(t) - n
        if v % 2:
            trip = left[::-1]
        else:
            trip = right
            assert self.word[tail:tail+n] == cross(a, b, False)[::-1]
        for j, edge in enumerate(trip):
            self.change(tail+j, [], [edge, edge], "insert")
        self.flank(tail+len(trip), x, a, b, not v % 2)
        if v % 2:
            self.across(i+len(left), t[:-n], trip+right, trip+right)
            self.erase(i, left)
        else:
            self.across(i+len(left)+n, t[n:-n], right+left[::-1], right+left[::-1])
            self.flank(i, x, a, b, False)
            self.erase(i+len(right)+n, left)
        self.arrange(i, new)


def solve(sizes, u, v, window):
    a, p, q, b = groups = bands(sizes)
    start = upper_then_lower(groups, u, v)
    run = Sweep(sum(groups, []), start, len(a+b)+1 if window else 0)
    i, j = (q, p) if u % 2 else (p, q)
    c, d = (b, a) if v % 2 else (a, b)
    k, t = twist(p, q, u), twist(a, b, v)
    if not window and v % 2 == 0:
        # Choose one schedule for the last exchange for every traveler.
        t[-len(a)*len(b):] = cross(a, b, False)[::-1]
    for h in reversed(range(len(i))):
        l = cross(a, i[:h], False) + cross(i[h+1:]+j, b)
        r = cross(c, i[:h], False) + cross(i[h+1:]+j, d)
        leg = cross(a, [i[h]], False)
        back = cross(c, [i[h]], False)[::-1]
        run.arrange(len(k), l + leg + t + back + r[::-1])
        run.switch_power(len(k)+len(l), i[h], a, b, t, v)
    w = len(p+q)
    mid = w*len(b)
    run.arrange(len(k), cross(i+j, b) + t + cross(i+j, d)[::-1])
    for h, y in enumerate(b):
        run.across(w*h, k, cross(p+q, [y]), cross(i+j, [y]))
    run.arrange(mid, t + k)
    for h, y in enumerate(reversed(d)):
        run.across(mid+len(t)+w*h, k, cross(p+q, [y])[::-1], cross(i+j, [y])[::-1])
    end = mid+len(t)
    run.erase(end+w*len(d), k)
    out, f = cross(p, d), cross(q, d)
    run.arrange(end, out[::-1] + f[::-1] + f + cross(c, p, False))
    run.erase(end+len(out), f[::-1])
    run.arrange(end, cross(c+d, p, False))
    for h, x in enumerate(p):
        run.across(mid+len(a+b)*h, t, cross(a+b, [x], False), cross(c+d, [x], False))
    last = mid+len(p)*len(a+b)
    if not window and v % 2 == 0:
        run.arrange(last+len(t), t[::-1])
    run.erase(last, t)
    e, f, outer = cross(a, p, False), cross(q, b), cross(p, b)
    run.arrange(0, f + outer + outer[::-1] + e)
    run.erase(len(f), outer)
    run.arrange(0, e + f)
    run.erase(0, e + f)
    assert not run.word
    return run


class Powers(unittest.TestCase):
    def test_windows(self):
        for m, u, v in product(range(1, 4), (-4, -3, 2, 3, 5), (-3, 2, 3, 4, 5)):
            with self.subTest(m=m, u=u, v=v):
                r = solve((m,)*4, u, v, True)
                self.assertEqual(r.peak, r.base)
                self.assertEqual(r.base, (8+2*abs(u)+2*abs(v))*m*m)
                self.assertEqual(r.count["slide"], m)
                self.assertEqual(r.count["collapse"], 3*m)
                self.assertEqual(r.count["insert"], 0)

    def test_elementary(self):
        for sizes in [(1,)*4, (2,)*4, (3,)*4, (3, 2, 1, 2)]:
            a, p, q, b = sizes
            us = (-4, 2, 6) if a != b else (-3, 2, 4)
            vs = (2, 4, 6) if a != b else (2, 3, 4, 5, 6)
            for u, v in product(us, vs):
                with self.subTest(sizes=sizes, u=u, v=v):
                    r = solve(sizes, u, v, False)
                    self.assertEqual(r.peak-r.base, 2*b)
                    self.assertEqual(r.count["insert"], b*p)
                    self.assertEqual(r.count["triangle"], 2*p*b*(v*a+abs(u)*q))

    def test_swap_costs(self):
        for m in range(1, 6):
            for u, v in ((2, 2), (2, 3), (-3, 3), (5, 6), (-9, 10)):
                with self.subTest(m=m, u=u, v=v):
                    r = solve((m,)*4, u, v, False)
                    main = abs(u*v)*m**4
                    sweeps = 4*(abs(u)+v)*m**3*(m-1)
                    mixed = m**2*(3*m-1)**2
                    reverse = 2*comb(m, 2)**2 if v % 2 == 0 else 0
                    self.assertEqual(r.count["swap"], main+sweeps+mixed+reverse)
                    self.assertLessEqual(r.count["swap"]-main, (4*(abs(u)+v)+10)*m**4)

    def test_cyclic_records(self):
        for u, v in product((-6, -4, -2, 2, 4, 6), repeat=2):
            groups = bands((1,)*4)
            w = upper_then_lower(groups, u, v)
            self.assertEqual(endpoint(list(range(4)), w), list(range(4)))
            for h in range(len(w)):
                self.assertEqual(sum(map(len, read(w[h:]+w[:h]))), 2*len(w))

    def test_three_exchanges(self):
        # Every input strand reaches every output through all 2m labels.
        for m in range(1, 9):
            a, b = bands((m, m))
            w = twist(a, b, 3)
            for x in a+b:
                past = {x}
                cone = []
                for e in w:
                    cone.append(bool(past.intersection(e)))
                    if cone[-1]:
                        past.update(e)
                for y in a+b:
                    future = {y}
                    needed = set()
                    for e, live in zip(w[::-1], cone[::-1]):
                        if future.intersection(e):
                            future.update(e)
                            if live:
                                needed.update(e)
                    self.assertEqual(needed, set(a+b))


if __name__ == "__main__":
    unittest.main()

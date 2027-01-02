"""Checks of tolerance.py that do not use its formulas. One of them is a cheat that must work."""
import itertools
import json
import math
import os
import shutil
import subprocess
import sys
import unittest

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import tolerance as T

try:
    from scipy import ndimage
except ImportError:
    ndimage = None


def largest(good, high):
    """Largest number with good(number), when everything below is good too."""
    return T.last(good, 0.0, high)


def extent(length, width, shift, start, stop, turn):
    """Height of a turned rectangle between two vertical lines, by clipping it there."""
    c, s = math.cos(turn), math.sin(turn)
    shape = [(shift + x * c - y * s, x * s + y * c) for x, y in
             ((-length / 2, -width / 2), (length / 2, -width / 2), (length / 2, width / 2), (-length / 2, width / 2))]
    for line, sign in ((start, 1), (stop, -1)):
        out = []
        for (ax, ay), (bx, by) in zip(shape, shape[1:] + shape[:1]):
            a, b = sign * (ax - line), sign * (bx - line)
            if a >= 0:
                out.append((ax, ay))
            if a * b < 0:
                out.append((line, ay + (by - ay) * a / (a - b)))
        shape = out
    return max(y for _, y in shape) - min(y for _, y in shape)


def spread(q, error, layer, count, seed, tilt=True):
    """Put all bars at random limits of their play, as solid bodies in space. Largest spread of the pins.

    Returns half the spread along x over the pins of one upper bar, and along y over the pins of one lower bar.
    Whatever is the same for all of them is only a slide of that bar.
    """
    rng = np.random.default_rng(seed)
    nx, ny, n = q["nx"], q["ny"], count
    half = lambda k: (np.arange(k) - (k - 1) / 2) * q["S"]
    cx, cy, play, grip = half(ny), half(nx), q["clear"] + 2 * error, q.get("grip") or 0
    upper, lower, beyond = T.guides(q)
    upper, lower = upper - 2 * error, lower - 2 * error
    reach = (q["m"] - 1) * q["pitch"] / 2 + (q["lane"] - q["pin"]) / 2 + 2 * error
    room = 2 * q["lift"] + .2 + grip + 6 * layer if tilt else 0.0

    def pick(*shape):  # mostly at the limits
        return np.where(rng.random((n, *shape)) < .8, np.sign(rng.random((n, *shape)) - .5), 2 * rng.random((n, *shape)) - 1)

    def roll(width, thick):  # a bar of this size between a floor and a ceiling
        return largest(lambda a: width * math.sin(a) + thick * math.cos(a) <= thick + room, .5) if room else 0.0

    def matrix(z, x, y, order):
        c, s, o, i = np.cos, np.sin, np.zeros_like(z), np.ones_like(z)
        rz = np.stack([c(z), -s(z), o, s(z), c(z), o, o, o, i], -1).reshape(*z.shape, 3, 3)
        rx = np.stack([i, o, o, o, c(x), -s(x), o, s(x), c(x)], -1).reshape(*z.shape, 3, 3)
        ry = np.stack([c(y), o, s(y), o, i, o, -s(y), o, c(y)], -1).reshape(*z.shape, 3, 3)
        return rz @ rx @ ry if order == "xy" else rz @ ry @ rx

    # Lower bars. Just below its top edge the middle line of a bar is held at both ends of its guide.
    a, b = play * pick(ny), play * pick(ny)
    low = matrix(-np.arctan((b - a) / lower), roll(lower, 7) * pick(ny), roll(q.get("D", q["B"]) - 2 * error, 7) * pick(ny), "xy")
    # Upper bars, held by channels that turn with the lid.
    hooks = 2 * q["Hx"] - 12.5 - grip - q["slip"] if grip else 1.0
    lid = math.asin(2 * (grip + 2 * error) / hooks) * pick() if grip else np.zeros(n)
    left = -(ny - 1) / 2 * q["S"] + beyond if beyond else -upper / 2
    c, d = play * pick(nx), play * pick(nx)
    up = matrix(lid[:, None] + np.arctan((d - c) / upper), roll(q["B"] - 2 * error, q["high"]) * pick(nx),
                roll(upper, q["high"]) * pick(nx), "yx")
    mid = cy + c + (d - c) * (0 - left) / upper
    origin = np.stack([-np.sin(lid)[:, None] * mid, np.cos(lid)[:, None] * mid, np.full((n, nx), q["high"] / 2)], -1)
    slide, height, sweep, lift = np.zeros((n, ny)), np.zeros((n, nx)), (pick(ny) + 1) / 2, (pick(nx) + 1) / 2
    for _ in range(4):
        foot = np.stack([cx + a + (b - a) * (slide + lower / 2) / lower, slide, np.full((n, ny), -.6)], -1) + .6 * low[..., 2]
        base = foot[:, None, :, :] + cy[None, :, None, None] * low[:, None, :, :, 1]          # foot of every pin
        o = (origin + height[..., None] * np.array([0, 0, 1.0]))[:, :, None, :]
        normal, axis = up[:, :, None, :, 2], low[:, None, :, :, 2]
        long = ((o - base) * normal).sum(-1) / (axis * normal).sum(-1)                       # up to the middle of the maze
        hit = base + long[..., None] * axis - o
        xi, eta = (hit * up[:, :, None, :, 0]).sum(-1), (hit * up[:, :, None, :, 1]).sum(-1)
        tall, deep = np.ptp(long, axis=2), np.ptp(eta, axis=1)
        height += q["high"] / 2 - long.min(2) + lift * np.maximum(0, room - tall)
        slide += -reach - eta.min(1) + sweep * (2 * reach - deep)
    fits = (np.abs(eta).max((1, 2)) < reach + .001) & (long.min((1, 2)) > q["high"] / 2 - .001) & (long.max((1, 2)) < q["high"] / 2 + room + .001)
    return np.ptp(xi - cx, axis=2)[fits].max() / 2, np.ptp(eta, axis=1)[fits].max() / 2, int(fits.sum())


def classes(tables, m):
    """Number of the group of positions that legal single pushes connect, for every legal position of 2 by 2 bars."""
    legal = {s for s in itertools.product(range(m), repeat=4) if all(tables[i][j][s[i]][s[2 + j]] for i in (0, 1) for j in (0, 1))}
    group = {}
    for s in sorted(legal):
        if s not in group:
            group[s], todo = s, [s]
            while todo:
                t = todo.pop()
                for k in range(4):
                    for d in (-1, 1):
                        v = t[:k] + (t[k] + d,) + t[k + 1:]
                        if v in legal and v not in group:
                            group[v] = s
                            todo.append(v)
    return group


def places(table, m, q, error, off, coarse=10, fine=9):
    """Little squares of slide positions where a pin can be without touching, when it may be off by this much."""
    p, lam, step = q["pitch"], q["lane"] / 2, q["pitch"] / (coarse * fine)
    pad = int(round(off / step)) + 1
    at = (np.arange(-pad, m * coarse * fine + pad) + .5) * step - p / 2
    x, y = np.meshgrid(at, at, indexing="ij")
    hole = np.zeros(x.shape, bool)
    for u, v in itertools.product(range(m), repeat=2):
        for a, b in ((0, 0), (0, 1), (1, 0)):
            if u + a < m and v + b < m and table[u][v] and table[u + a][v + b]:
                hole |= np.hypot(x - np.clip(x, u * p, (u + a) * p), y - np.clip(y, v * p, (v + b) * p)) <= lam
        if u + 1 < m and v + 1 < m and table[u][v] and table[u + 1][v] and table[u][v + 1] and table[u + 1][v + 1]:
            hole |= (x >= u * p) & (x <= (u + 1) * p) & (y >= v * p) & (y <= (v + 1) * p)
    away = ndimage.distance_transform_edt
    soft = away(away(~hole) * step <= q["soft"]) * step > q["soft"]         # round the corners of the walls
    free = away(soft) * step >= q["pin"] / 2 - 2 * error - 1.5 * step       # a little too generous, never too strict
    free = ndimage.maximum_filter(free, 2 * (pad - 1) + 1)[pad:-pad, pad:-pad]
    return free.reshape(m * coarse, fine, m * coarse, fine).any((1, 3))


def pieces(tables, m, q, error, off):
    """Which groups of legal positions hang together when all four bars may move at once. Also counts forbidden squares."""
    f = [[places(tables[i][j], m, q, error, off) for j in (0, 1)] for i in (0, 1)]
    free = (f[0][0][:, None, :, None] & f[0][1][:, None, None, :] & f[1][0][None, :, :, None] & f[1][1][None, :, None, :])
    label, _ = ndimage.label(free, np.ones((3,) * 4))
    spots = np.argwhere(free)
    group, seen, wrong = classes(tables, m), {}, 0
    found = np.unique(np.column_stack([label[free], spots // 10]), axis=0)
    for k, *s in found.tolist():
        if tuple(s) in group:
            seen.setdefault(k, set()).add(group[tuple(s)])
        else:
            wrong += 1
    return seen, wrong, len(set(group.values()))


RING = [[[[0, 1], [1, 1]], [[1, 1], [0, 1]]], [[[1, 0], [1, 1]], [[1, 1], [1, 0]]]]  # one closed place in every maze


def node(script):
    exe = shutil.which("node")
    if not exe:
        raise unittest.SkipTest("needs node")
    run = subprocess.run([exe, "-e", script], cwd=os.path.dirname(HERE), capture_output=True, text=True, timeout=60)
    if run.returncode:
        raise unittest.SkipTest("the parts files do not load: " + run.stderr[-200:])
    return json.loads(run.stdout)


class Channel(unittest.TestCase):
    def test_turn(self):
        """No bar turns further than the bound, whether it ends inside its channel or sticks out at both ends."""
        rng, best = np.random.default_rng(1), 0
        for _ in range(400):
            width, play, long, bar = rng.uniform((20, .2, 90, 90), (55, .8, 260, 320))
            shift = rng.uniform(-60, 60)
            start, stop = -long / 2, long / 2
            held = min(stop, shift + bar / 2) - max(start, shift - bar / 2)
            if held < 80:
                continue
            turn = largest(lambda a: extent(bar, width, shift, start, stop, a) <= width + 2 * play, .1)
            bound = math.atan(2 * play / (held - 1))
            self.assertLess(turn, bound)
            best = max(best, turn / bound)
        self.assertGreater(best, .97)


class Drift(unittest.TestCase):
    def test_poses(self):
        """Solid bars at the limits of their play never carry a pin further than the bound, and nearly reach it."""
        for make, size in ((T.flush, (2, 2, 5)), (T.flush, (4, 4, 5)), (T.drawers, (3, 3, 4)), (T.drawers, (4, 4, 5))):
            for clear, error, layer in ((.35, 0, 0), (.35, .1, .05), (.5, .2, .05)):
                q = make(*size, clear=clear)
                bound = T.drift(q, error, layer)
                x, y, fits = spread(q, error, layer, 12000, 7)
                with self.subTest(make=make.__name__, size=size, clear=clear, error=error, x=x, y=y, **bound):
                    self.assertGreater(fits, 300)
                    self.assertLess(x, bound["dx"] + 1e-4)
                    self.assertLess(y, bound["dy"] + 1e-4)
                    self.assertGreater(x, .8 * bound["dx"])
                    self.assertGreater(y, .7 * bound["dy"])

    def test_turning_matters(self):
        """The same check catches a bound that forgets the turn."""
        q = T.flush(2, 2, 5)
        x, _, _ = spread(q, 0, 0, 12000, 7, tilt=False)
        self.assertGreater(x, 1.3 * q["clear"])


@unittest.skipUnless(ndimage, "needs scipy")
class Cheating(unittest.TestCase):
    def test_random_mazes(self):
        """Below the bound, moving all bars at once joins no two groups of positions that single pushes keep apart."""
        rng, q, several = np.random.default_rng(3), T.flush(2, 2, 3, socket=0), 0
        self.assertTrue(T.blocked(q, 1.2 + 1.05, 1.2 + 1.05, .05))  # with the size of a little square
        for _ in range(25):
            tables = (rng.random((2, 2, 3, 3)) < .68).astype(int).tolist()
            seen, wrong, number = pieces(tables, 3, q, .05, 1.2)
            self.assertEqual(wrong, 0)
            self.assertEqual(sorted(len(s) for s in seen.values()), [1] * number)
            several += number > 1
        self.assertGreater(several, 10)

    def test_ring(self):
        """Two positions that no push connects stay apart below the bound. Above it the cheat works."""
        q = T.flush(2, 2, 3, socket=0)
        seen, wrong, number = pieces(RING, 2, q, 0, 1.2)
        self.assertEqual((wrong, number, sorted(len(s) for s in seen.values())), (0, 2, [1, 1]))
        seen, wrong, number = pieces(RING, 2, q, 0, 2.6)
        self.assertEqual((number, max(len(s) for s in seen.values())), (2, 2))
        self.assertGreater(wrong, 0)


class Sharp(unittest.TestCase):
    def test_cheat(self):
        """Deliberate failure: an explicit cheat in the ring that works just above the bound, and not just below it."""
        q = T.flush(2, 2, 3, socket=0)
        p, lam, r, rho = q["pitch"], q["lane"] / 2, q["pin"] / 2, q["soft"]
        k, s = p - lam - rho, lam - r

        def gap(x, y):  # from a pin to the walls of a maze whose place (0, 0) is closed
            return min(math.hypot(max(0, x - k), max(0, y - k)) - rho - r, p + s - x, p + s - y)

        def worst(c):
            stops = [(0, 0, 0, 0), (c / p, 0, c, 0), (c / p, c / p, c, c), (1 - c / p, 1 - c / p, c, c), (1 - c / p, 1, c, 0), (1, 1, 0, 0)]
            low = math.inf
            for one, two in zip(stops, stops[1:]):
                for t in np.linspace(0, 1, 2001):
                    u, v, a, b = (e + (f - e) * t for e, f in zip(one, two))
                    low = min(low, gap(p * u + a, p * (1 - v) + b), gap(p * (1 - u) + a, p * v + b))
            return low

        bound = largest(lambda t: T.blocked(q, t, t), 9)
        self.assertAlmostEqual(bound, 2.382, 3)
        self.assertGreaterEqual(worst(bound + .01), -1e-9)
        self.assertLess(worst(bound - .01), -.005)

    def test_jam(self):
        """Both ends of the safe range are real. A bar that is too thick for its channel does not go in."""
        for error in (.1, .17, .18, .2):
            q = T.drawers(3, 3, 4)
            fits = extent(100, q["B"] + 2 * error, 0, -50, 50, 0) <= q["B"] + 2 * q["clear"] - 2 * error
            self.assertEqual(fits, T.margins(q, error)["channel"] >= 0)

    def test_friction(self):
        """Try all friction forces at two opposite corners. A push locks the bar exactly where the formula says."""
        t = np.linspace(-.35, .35, 141)
        one, two = np.meshgrid(t, t)
        for guide, width in ((40, 50), (118, 51), (15, 50)):
            for push in np.linspace(0, 250, 251):
                locks = ((one * (push - width / 2) + two * (push + width / 2)).max() >= guide)
                self.assertEqual(locks, guide <= .35 * max(2 * push, width))


class Parts(unittest.TestCase):
    def test_frames(self):
        """The sizes used here are the sizes of the parts."""
        got = node("""
            const pick = (m, n) => m[n] || m, F = pick(require("./flush-parts.js"), "FlushParts"), D = pick(require("./drawers-parts.js"), "DrawersParts"), out = [];
            for (const clear of [.35, .5]) for (const [n, m] of [[2, 5], [4, 5], [3, 4], [4, 4]])
              out.push([n, m, clear, m % 2 && F.frame({nx: n, ny: n, m, home: Array(2 * n).fill((m - 1) / 2)}, {clear}), D.frame({nx: n, ny: n, m, home: Array(2 * n).fill(0)}, {clear})]);
            console.log(JSON.stringify(out));""")
        for n, m, clear, *frames in got:
            for make, frame in zip((T.flush, T.drawers), frames):
                if frame:
                    q = make(n, n, m, clear=clear)
                    for key in q:
                        if key in frame:
                            self.assertAlmostEqual(q[key], frame[key], 2, (make.__name__, n, m, clear, key))
                    self.assertAlmostEqual(T.margins(frame)["cheat"], T.margins(q)["cheat"], 2)

    def test_mazes(self):
        """In every real maze a pin stays out of closed places up to the bound, not much beyond, and fits every lane."""
        got = node("""
            const pick = (m, n) => m[n] || m, W = pick(require("./window.js"), "CrossedWindow"), out = {};
            for (const kind of ["flush", "drawers"]) out[kind] = require("./kits-" + kind + ".json").slice(0, 2).flatMap(k => k.bars.flatMap(b => b.rules.map((rule, j) =>
              ({m: k.m, rule, shape: W.outline(rule, k.m, kind === "flush" ? {pocket: {cell: k.home[0] * k.m + k.home[k.nx], radius: 5}} : {sy: -1})}))));
            console.log(JSON.stringify(out));""")
        for kind, make in (("flush", T.flush), ("drawers", T.drawers)):
            for error in (0, .1):
                loose = tight = 0
                for maze in got[kind]:
                    m, rule, q = maze["m"], maze["rule"], make(2, 2, maze["m"])
                    p, r, mid = q["pitch"], q["pin"] / 2, (m - 1) / 2
                    rings = [np.array(ring) for ring in maze["shape"]]
                    a, b = np.concatenate(rings), np.concatenate([np.roll(ring, -1, 0) for ring in rings])

                    d = b - a

                    def away(z, k):  # from every point to every chosen piece of wall
                        t = np.clip(((z[:, None] - a[k]) * d[k]).sum(-1) / (d[k] ** 2).sum(-1), 0, 1)
                        return np.hypot(*np.moveaxis(z[:, None] - a[k] - t[..., None] * d[k], -1, 0))

                    def gap(points):  # from the middle of a pin to the wall, 0 inside the wall, at most 4
                        middle = points.mean(0, keepdims=True)
                        size = np.hypot(*(points - middle).T).max()
                        near = away(points, away(middle, slice(None))[0] < size + 4).min(1, initial=4)
                        y = points[:, None, 1]
                        over = (a[:, 1] > y) != (b[:, 1] > y)
                        with np.errstate(divide="ignore", invalid="ignore"):
                            cross = over & (points[:, None, 0] < a[:, 0] + (y - a[:, 1]) * d[:, 0] / d[:, 1])
                        return np.where(cross.sum(1) % 2, near, 0)

                    def spot(u, v):
                        return np.array([-(u - mid) * p, (v - mid) * p * (1 if kind == "flush" else -1)])

                    bound = largest(lambda t: T.blocked(q, t, t, error), 9)
                    for u, v in itertools.product(range(m), repeat=2):
                        if not rule[u * m + v]:
                            for more in (-.05, .05):
                                t = np.linspace(-1, 1, 21) * (p / 2 + bound + more)
                                square = spot(u, v) + np.stack(np.meshgrid(t, t), -1).reshape(-1, 2)
                                enters = (gap(square) >= r - 2 * error).any()
                                loose += more > 0 and enters
                                tight += more < 0 and enters
                            continue
                        for w in ((u + 1, v), (u, v + 1)):
                            if max(w) < m and rule[w[0] * m + w[1]]:
                                lane = np.linspace(spot(u, v), spot(*w), 31)
                                self.assertGreater(gap(lane).min() - r - 2 * error, T.margins(q, error)["lane"] - .03)
                self.assertEqual(tight, 0, kind)
                self.assertGreater(loose, 0, kind)


class Note(unittest.TestCase):
    def test_table(self):
        """The note shows the numbers that the program computes."""
        with open(os.path.join(HERE, "..", "..", "..", "research", "universal", "crossbar_tolerance.md"), encoding="utf8") as f:
            note = f.read()
        for line in T.table():
            self.assertIn(line, note)


if __name__ == "__main__":
    unittest.main()

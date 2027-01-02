"""Checks of crossbar_tilt.py that do not use its formulas: stiff bodies placed in space, exact cheats, boxes of poses."""
import itertools
import json
import math
import os
import shutil
import subprocess
import sys
import unittest
from fractions import Fraction as F

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import crossbar_tilt as C  # noqa: E402


def turned(z, y, x):
    """Rotation matrices with columns along, across, up. Turn about z last."""
    c, s, o, i = np.cos, np.sin, np.zeros_like(z), np.ones_like(z)
    make = lambda *e: np.stack(e, -1).reshape(*z.shape, 3, 3)
    return make(c(z), -s(z), o, s(z), c(z), o, o, o, i) @ make(c(y), o, s(y), o, i, o, -s(y), o, c(y)) @ make(i, o, o, o, c(x), -s(x), o, s(x), c(x))


# Which random numbers are scaled together.
GROUPS = dict(lid=0, off_u=1, yaw_u=1, off_l=2, yaw_l=2, roll_l=3, nod_l=4, roll_u=5, nod_u=6)
KINDS = 7


class Stack:
    """Random stacks of one tray, a lid, nx upper and ny lower bars. Every contact is tested at corners of solids.

    The lower bars lie on the floor and the upper bars press against the lid, or the other way round. Each
    random pose is scaled until it just fits. Heights start at the drawn floor.
    """

    def __init__(self, q, error, layer, count, seed):
        self.q, self.e, self.l, self.n = q, error, layer, count
        rng = np.random.default_rng(seed)
        nx, ny = q["nx"], q["ny"]
        pick = lambda *shape: np.where(rng.random((count, *shape)) < .8, np.sign(rng.random((count, *shape)) - .5), 2 * rng.random((count, *shape)) - 1)
        self.flush = "Hx" in q
        half = lambda k: (np.arange(k) - (k - 1) / 2) * q["S"]
        self.X, self.Y = half(ny), half(nx)
        self.run = (q["m"] - 1) * q["pitch"]
        self.slide_u, self.slide_l = pick(nx) * self.run / 2, pick(ny) * self.run / 2
        self.raw = dict(lid=pick(3), off_u=pick(nx), yaw_u=pick(nx), roll_u=pick(nx), nod_u=pick(nx),
                        off_l=pick(ny), yaw_l=pick(ny), roll_l=pick(ny), nod_l=pick(ny))
        for k in ("roll_u", "nod_u", "roll_l", "nod_l"):  # often one tilt only, because tilts share the same room
            self.raw[k] = self.raw[k] * (rng.random(self.raw[k].shape) < .6)
        self.up = rng.random(count) < .8

    def pose(self, size):
        q, e, l, n = self.q, self.e, self.l, self.n
        r = {k: self.raw[k] * size[:, GROUPS[k], None] for k in self.raw}
        p = q["clear"] + 2 * e
        # Lid
        if self.flush:
            span = 2 * q["Hx"] - 12.5 - q["grip"] - q["slip"]
            f = turned(r["lid"][:, 0] * 2 * (q["grip"] + 2 * e) / span, .02 * r["lid"][:, 1], .02 * r["lid"][:, 2])
        else:
            f = turned(np.zeros(n), np.zeros(n), np.zeros(n))
        # Upper bars in the frame that guides them. Stations are the ends of the guided stretch.
        if self.flush:
            lo = np.maximum(-q["Hx"], -q["Hx"] + self.slide_u) + 1.5
            hi = np.minimum(q["Hx"], q["Hx"] + self.slide_u) - 1.5
        else:
            first = -(q["ny"] - 2) / 2 * q["S"] - (q["S"] - q["D"]) / 2 + q["clear"]
            lo, hi = np.full_like(self.slide_u, first + 1), np.full_like(self.slide_u, q["X"])
        a, b = p * r["off_u"], p * r["yaw_u"]
        yaw = np.arctan((b - a) / (hi - lo))
        rel = turned(yaw, .06 * r["nod_u"], .12 * r["roll_u"])
        up = f[:, None] @ rel
        mid = np.stack([self.slide_u, self.Y + a + (self.slide_u - lo) * np.tan(yaw), np.zeros_like(a)], -1)
        o = (f[:, None] @ mid[..., None])[..., 0]                                    # middle of the bar, height still free
        # Lower bars: columns along (y), across, up. Written as along, -across, up to stay right-handed.
        if self.flush:
            lo_l = np.maximum(-q["Hy"], -q["Hy"] + self.slide_l) + 1.5
            hi_l = np.minimum(q["Hy"], q["Hy"] + self.slide_l) - 1.5
            centre = self.slide_l
        else:
            lo_l = np.full_like(self.slide_l, q["y0"])
            hi_l = q["end"] + self.slide_l - self.run / 2 - 2.5
            centre = self.slide_l - 0.0                                              # of the pin row
        c, d = p * r["off_l"], p * r["yaw_l"]
        yaw_l = np.arctan((d - c) / (hi_l - lo_l))
        low = turned(math.pi / 2 - yaw_l, .06 * r["nod_l"], .2 * r["roll_l"])
        w = np.stack([self.X + c + (centre - lo_l) * np.tan(yaw_l), centre, np.zeros_like(c)], -1)
        return dict(f=f, up=up, rel=rel, o=o, low=low, w=w, lo=lo, hi=hi, lo_l=lo_l, hi_l=hi_l)

    def settle(self, s):
        """Give every part its height and say which poses fit."""
        q, e, l = self.q, self.e, self.l
        nx, ny = q["nx"], q["ny"]
        bu, bl = q["B"] / 2 - e, q.get("D", q["B"]) / 2 - e
        tu, tl = q["high"] - 2 * l, 7 - 2 * l
        ok = np.ones(self.n, bool)
        plane = lambda c, m, x, y: c[..., 2] - (m[..., 0, 2] * (x - c[..., 0]) + m[..., 1, 2] * (y - c[..., 1])) / m[..., 2, 2]
        top = 7 + q["lift"]                                                          # of the tray walls
        shape = C.SHAPE["flush" if self.flush else "drawers"]
        # Lid: its lower plane, as high as the hooks let it.
        rise = shape["rise"] + (q["grip"] if self.flush else q["clear"]) + 2 * e + 2 * l
        roof = top + q["high"] + q["lift"] + l
        lid = np.stack([np.zeros(self.n), np.zeros(self.n), np.full(self.n, roof)], -1)
        if self.flush:
            hooks = [(x, y) for x in (-q["Hx"] + 6 + q["grip"] + q["slip"], 0, q["Hx"] - 6.5) for y in (-q["Hy"] + 5.5, q["Hy"] - 5.5)]
            lid[:, 2] += roof + rise - np.max([plane(lid, s["f"], x, y) for x, y in hooks], 0)
            for x, y in itertools.product((-q["Hx"] + 1.5, q["Hx"] - 1.5), (-q["Hy"] + 1.5, q["Hy"] - 1.5)):
                ok &= plane(lid, s["f"], x, y) >= roof - 2 * l - 1e-9
        else:
            lid[:, 2] += rise
        # Lower bars on the floor.
        low, w = s["low"], s["w"]
        along, across, up = low[..., 0], -low[..., 1], low[..., 2]                   # across now points to +x
        floor = -l
        ends = [(s["lo_l"][..., None] if k else s["hi_l"][..., None]) for k in (0, 1)]
        spots = []
        for end in ends:
            for side in (-bl, bl):
                y = end[..., 0]
                lam = (y - w[..., 1] - side * across[..., 1] + tl / 2 * up[..., 1]) / along[..., 1]
                spots.append(w[..., 2] + lam * along[..., 2] + side * across[..., 2] - tl / 2 * up[..., 2])
        w[..., 2] += floor - np.min(spots, 0)
        # Walls of the lower bars, at the parts of a side face below the top of the wall.
        crest, play = top - shape["crest"] - l, q["clear"] + 2 * e
        for end in ends:
            for side in (-1, 1):
                lam = (end[..., 0] - w[..., 1] - side * bl * across[..., 1]) / along[..., 1]
                face = w + lam[..., None] * along + side * bl * across
                z = np.minimum(tl / 2 - shape["shoulder"], (crest - face[..., 2]) / up[..., 2])
                for h in (z, np.full_like(z, -tl / 2 + .4)):
                    x = face[..., 0] + h * up[..., 0]
                    ok &= (side * (x - self.X) <= bl + play + 1e-9).all(1)
        # Upper bars pressed against the lid, over the stretch where the lid covers them.
        uu, o, f = s["up"], s["o"], s["f"]
        x0, x1 = (-q["Hx"] + 6 + q["grip"] + q["slip"], q["Hx"] - 6.5) if self.flush else (-q["X"] + 4, q["X"] - 4)
        ends_u = (np.maximum(x0, -q["X"] + self.slide_u + self.run / 2 if not self.flush else -q["Hx"] + self.slide_u),
                  np.minimum(x1, q["Hx"] + self.slide_u) if self.flush else np.full_like(self.slide_u, x1))
        gap = []
        for end in ends_u:
            for side in (-bu, bu):
                lam = (end - o[..., 0] - side * uu[..., 0, 1]) / uu[..., 0, 0]
                c = o + lam[..., None] * uu[..., 0] + side * uu[..., 1] + tu / 2 * uu[..., 2]
                gap.append(plane(lid[:, None], f[:, None], c[..., 0], c[..., 1]) - c[..., 2])
        o[..., 2] += np.min(gap, 0)
        # They rest on the cabinet or tray, and on every lower bar that they cross.
        rests = []
        for side in (-bu, bu):
            for end in ends_u if self.flush else (np.maximum(ends_u[0], s["lo"] - 1), ends_u[1]):
                lam = (end - o[..., 0] - side * uu[..., 0, 1]) / uu[..., 0, 0]
                rests.append((o + lam[..., None] * uu[..., 0] + side * uu[..., 1] - tu / 2 * uu[..., 2])[..., 2] - (top - l))
        room = np.min(rests, 0)
        for j in range(ny):
            for sx, sy in itertools.product((-bl, bl), (-bu + 1, bu - 1)):
                x = np.maximum(self.X[j] + sx, ends_u[0] + 1) * np.ones_like(room)
                y = self.Y + sy
                under = plane(o - tu / 2 * uu[..., 2], uu, x, y)
                over = plane((w + tl / 2 * up)[:, None, j], low[:, None, j], x, y)
                room = np.minimum(room, under - over)
        ok &= (room >= -1e-9).all(1)
        o[..., 2] -= np.where(self.up, 0, 1)[:, None] * np.maximum(0, room) * .999
        # Rails that guide the upper bars.
        g = s["f"] if self.flush else np.broadcast_to(np.eye(3), (self.n, 3, 3))
        r = np.einsum("nki,nmkj->nmij", g, uu)                                       # the bar seen from the lid
        c = np.einsum("nki,nmk->nmi", g, o - (lid[:, None] if self.flush else 0))
        bottom = -(q["high"] + q["lift"]) + shape["foot"] + l if self.flush else top
        for end in (s["lo"], s["hi"]):
            for side in (-1, 1):
                lam = (end - c[..., 0] - side * bu * r[..., 0, 1]) / r[..., 0, 0]
                face = c + lam[..., None] * r[..., 0] + side * bu * r[..., 1]
                z = np.maximum(-tu / 2 + shape["bevel"], (bottom - face[..., 2]) / r[..., 2, 2])
                for h in (z, np.full_like(z, tu / 2 - shape["bevel"])):
                    y = face[..., 1] + h * r[..., 1, 2]
                    ok &= (side * (y - self.Y) <= bu + play + 1e-9).all(1)
        return ok

    def run_all(self):
        """Make the kinds of play as large as they fit, one after the other in a random order, and then once more."""
        rng = np.random.default_rng(1)
        order = np.argsort(rng.random((self.n, KINDS)), 1)
        size, rows = np.zeros((self.n, KINDS)), np.arange(self.n)
        for step in range(2 * KINDS):
            k = order[:, step % KINDS]
            lo, hi = size[rows, k].copy(), np.ones(self.n)
            for bit in range(14):
                t = hi if bit == 0 else (lo + hi) / 2
                size[rows, k] = t
                fits = self.settle(self.pose(size))
                lo, hi = np.where(fits, t, lo), np.where(fits, hi, t)
            size[rows, k] = lo
        s = self.pose(size)
        return s, self.settle(s), size

    def drift(self, plane):
        """Where every pin meets the plane of the maze, this far above the lower face. Seen from the upper bar."""
        q, l = self.q, self.l
        s, ok, size = self.run_all()
        tu = q["high"] - 2 * l
        o = s["o"] + (plane - l - tu / 2) * s["up"][..., 2]
        foot = s["w"][:, None, :, :] + self.Y[None, :, None, None] * s["low"][:, None, :, :, 0]
        axis = s["low"][:, None, :, :, 2]
        normal = s["up"][:, :, None, :, 2]
        h = ((o[:, :, None] - foot) * normal).sum(-1) / (axis * normal).sum(-1)
        hit = foot + h[..., None] * axis - o[:, :, None]
        xi, eta = (hit * s["up"][:, :, None, :, 0]).sum(-1), (hit * s["up"][:, :, None, :, 1]).sum(-1)
        # The middle of a maze column is at X_j along the bar.
        u1 = s["up"][:, :, 0, 0]
        dx = xi - self.X + o[..., 0][:, :, None] / u1[:, :, None]
        turn = np.abs(s["rel"][:, :, 1, 0] / s["rel"][:, :, 0, 0])
        return dict(ok=ok, size=size, dx=dx, eta=eta, turn=turn, spread_x=np.ptp(xi - self.X, axis=2) / 2, spread_y=np.ptp(eta, axis=1) / 2, h=h)


CASES = [(make, size, settings) for make, size in ((C.flush, (2, 2, 5)), (C.flush, (4, 4, 5)), (C.drawers, (2, 3, 4)), (C.drawers, (4, 4, 5)))
         for settings in ((.35, 0, 0), (.35, .1, .05), (.5, .2, .05))]


class Space(unittest.TestCase):
    def test_flat_box(self):
        """Theorem 1 on random turns, and both of its bounds are nearly reached."""
        rng = np.random.default_rng(2)
        best = [0, 0]
        for _ in range(4000):
            long, wide, thick, room = rng.uniform((60, 20, 3, .1), (200, 55, 8, 3))
            nod, roll = C.tilts(long, wide, thick, room)
            d = rng.normal(size=2) * rng.choice([[1, 0], [0, 1], [1, 1]])
            if not d.any():
                continue
            row = lambda a: np.append(d * a, math.sqrt(1 - a * a * (d @ d)))
            size = C.last(lambda a: long * abs(d[0]) * a + wide * abs(d[1]) * a + thick * row(a)[2] <= thick + room, 0, .3 / math.hypot(*d))
            u, v, _ = np.abs(row(size))
            self.assertLessEqual(u, nod + 1e-9)
            self.assertLessEqual(v, roll + 1e-9)
            best = [max(best[0], u / nod), max(best[1], v / roll)]
        self.assertGreater(min(best), .999)

    def test_poses(self):
        """Stiff bodies at the limits of their play in space never carry a pin further than Theorem 2 allows."""
        for make, size, (clear, error, layer) in CASES:
            q = make(*size, clear=clear)
            b = C.space(q, error, layer)
            found = Stack(q, error, layer, 1200, 5).drift(b["plane"])
            ok = found["ok"] & (np.abs(found["eta"]).max((1, 2)) < b["reach"])
            (x0, y0), (x1, y1) = b["ends"]
            share = found["turn"][ok][:, :, None] / b["yaw_upper"]                # of the largest turn of this upper bar
            dx, dy = np.abs(found["dx"][ok]), found["spread_y"][ok]
            with self.subTest(make=make.__name__, size=size, clear=clear, error=error, x=dx.max(), of=max(x0, x1), y=dy.max(), to=max(y0, y1)):
                self.assertGreater(ok.sum(), 400)
                self.assertLess(share.max(), 1 + 1e-6)
                self.assertLess((dx - x0 - share * (x1 - x0)).max(), 1e-6)
                self.assertLess(dy.max(), max(y0, y1) + 1e-6)
                self.assertGreater(dx.max(), .7 * max(x0, x1))
                self.assertGreater(dy.max(), .85 * max(y0, y1))


class Turns(unittest.TestCase):
    def test_exact_cheat(self):
        """The cheat by shifting alone, in fractions. It works at 2.382 mm of side play and not at 2.381."""
        pitch, k, slack, q = F(9), F(37, 10), F(4, 5), F(9, 2)

        def far_enough(one, two):
            """A straight way keeps the distance q from the square of half side k around the closed place."""
            cuts = {F(0), F(1)}
            for a, b in zip(one, two):
                cuts |= {(z - a) / (b - a) for z in (-k, k) if a != b and 0 < (z - a) / (b - a) < 1}
            cuts = sorted(cuts)
            for s, t in zip(cuts, cuts[1:]):
                ends = [[a + (b - a) * w for a, b in zip(one, two)] for w in (s, t)]
                mid = [(a + b) / 2 for a, b in zip(*ends)]
                live = [i for i in (0, 1) if abs(mid[i]) > k]
                gap = [[abs(e[i]) - k for i in live] for e in ends]
                if not live:
                    return False
                step = [b - a for a, b in zip(*gap)]
                size = sum(d * d for d in step)
                w = min(F(1), max(F(0), -sum(a * d for a, d in zip(gap[0], step)) / size)) if size else F(0)
                if sum((a + w * d) ** 2 for a, d in zip(gap[0], step)) < q * q:
                    return False
            return all(-slack <= z <= pitch + slack for p in (one, two) for z in p)

        def works(c):
            s = c / pitch
            stops = [(0, 0, 0, 0), (s, 0, c, 0), (s, s, c, c), (1 - s, 1 - s, c, c), (1 - s, 1, c, 0), (1, 1, 0, 0)]
            one = [(pitch * u + a, pitch * (1 - v) + b) for u, v, a, b in stops]
            two = [(pitch * (1 - u) + a, pitch * v + b) for u, v, a, b in stops]
            return all(far_enough(a, b) for way in (one, two) for a, b in zip(way, way[1:]))

        self.assertTrue(works(F(2382, 1000)))
        self.assertFalse(works(F(2381, 1000)))

    def test_turns_do_not_help(self):
        """Intervals: with 2.37 mm of side play no pin of a turning bar gets past, for every turn of both bars."""
        for size in ((2, 2, 5), (4, 4, 5), (2, 2, 7)):
            q = C.still(2.37) if size == (2, 2, 5) else C.flush(*size, clear=2.37, lane=7, pin=5.4, lift=.4, grip=.35, socket=0)
            t = C.turning(q, 2.37)
            self.assertGreater(min(t["upper"], t["lower"]), 0)
            reach = (q["m"] - 1) * 4.5 + .8
            far_x, far_y = (q["ny"] - 1) / 2 * q["S"], (q["nx"] - 1) / 2 * q["S"]
            deep_u, deep_l = q["Hx"] - far_x - reach - 2.5 - 2.37, q["Hy"] - far_y - reach - 2.5 - 2.37
            boxes = np.array([[0, t["most_u"], 0, t["most_l"]]])
            tried = 0
            while len(boxes):
                tried += len(boxes)
                self.assertLess(tried, 400000)
                t0, t1, s0, s1 = boxes.T
                long = np.hypot(1, t1)                                            # one over the cosine
                dx = far_x * (long - 1) + (2.37 - s0 * deep_l) * long + reach * t1
                dy = reach * (long - 1) + far_y * (1 - 1 / np.hypot(1, s1)) + 2.37 - t0 * deep_u
                far = np.hypot(np.maximum(0, .8 + dx), np.maximum(0, .8 + dy)) + 1e-9
                boxes = boxes[far >= 4.5]
                t0, t1, s0, s1 = boxes.T
                tm, sm = (t0 + t1) / 2, (s0 + s1) / 2
                boxes = np.concatenate([np.stack(b, 1) for b in ((t0, tm, s0, sm), (tm, t1, s0, sm), (t0, tm, sm, s1), (tm, t1, sm, s1))])
            self.assertGreater(tried, 4)

    def test_lid_helps(self):
        """Deliberate failure: when the guides turn too, the cheat works below the limit for side play."""
        q = C.still(.35)
        limit = C.only_side_play(q)
        self.assertAlmostEqual(limit, 2.382, 3)
        lid = math.asin(.7 / (2 * q["Hx"] - 12.5 - .35 - 9))
        self.assertGreaterEqual(C.cheat_gap(limit + 1e-6), 0)
        self.assertLess(C.cheat_gap(limit - .01), 0)
        self.assertGreater(C.cheat_gap(2.356, lid), 0)
        self.assertLess(C.cheat_gap(2.35, lid), 0)
        self.assertGreater(C.cheat_gap(2.333, lid, C.roll_gain(q)), 0)

    def test_bracket(self):
        """In space the guarantee for the ring holds up to 2.25 mm of side play."""
        self.assertGreater(C.margin(C.still(2.25), 0, 0), 0)
        self.assertLess(C.margin(C.still(2.26), 0, 0), 0)


class Bend(unittest.TestCase):
    def test_numbers(self):
        """Hand values for the pin of Flush in PLA under 100 N, and the push that tears it."""
        b = C.bending(C.flush(2, 2, 5), 100, "PLA")
        self.assertAlmostEqual(100 * 3.4 ** 3 / (3 * 2740 * 41.74), .01146, 4)
        self.assertAlmostEqual(b["pin"], .01146 + 100 * 3.4 / (.8901 * 1014.8 * 22.902), 3)
        self.assertAlmostEqual(b["stress"], 340 / 15.459, 1)

    def test_tongue(self):
        """The flat stress calculation gives a straight tongue a little more than the beam formula, never less."""
        try:
            import crossbar_walls as W
        except ImportError:
            raise unittest.SkipTest("needs scipy")
        for n in (2, 3, 4):
            tip = -21.5 + 3.5 + 9 * (n - 1) + 5.5                                      # upper end of the tongue
            shape = [[(-21.5, -21.5), (-5.5, -21.5), (-5.5, tip), (5.5, tip), (5.5, -21.5), (21.5, -21.5), (21.5, 21.5), (-21.5, 21.5)]]
            rule = [0 if k // 5 == 2 and k % 5 < n else 1 for k in range(25)]
            d, where = W.give(dict(m=5, rule=rule, shape=shape), 16.7, rims=True)
            span = 9 * (n - 1) + 3.5
            beam = 4 * (span / 11) ** 3 + span * 2.7 * 1.2 / 11
            self.assertGreater(d, beam)
            self.assertLess(d, 1.6 * beam)


class Solids(unittest.TestCase):
    def test_lid_rises(self):
        """Slices of the real solids: the lid of Flush rises 0.55 mm and that of Drawers 0.35 mm before its slopes meet."""
        node, here = shutil.which("node"), os.path.dirname(os.path.abspath(__file__))
        if not node:
            raise unittest.SkipTest("needs node")
        for kind, axis, lid in (("flush", 0, "Lid"), ("drawers", 1, "Lid")):
            script = """const {dump} = require("./dump.js"), kit = require("./kits-%s.json")[0];
                const d = dump(kit, 0); console.log(JSON.stringify({q: d.q, parts: d.parts.filter(p => p.role === "tray" || p.role === "lid").map(p => ({v: p.v, f: p.f}))}));""" % kind
            run = subprocess.run([node, "-e", script], cwd=os.path.join(here, "flush-drawers"), capture_output=True, text=True, timeout=60)
            if run.returncode:
                raise unittest.SkipTest("the parts files do not load: " + run.stderr[-200:])
            d = json.loads(run.stdout)
            q, step = d["q"], .01
            across = np.arange(-q["Hy"] + .5, -q["Hy"] + 10.5, step) + .003 if kind == "flush" else np.arange(-q["X"] - .5, -q["X"] + 9, step) + .003
            z = np.arange(q["zA"] - .5, q["zA"] + 11, step) + .003
            cut = []
            for p in d["parts"]:
                v, f = np.array(p["v"], float), np.array(p["f"])
                s = v[:, axis] - .01
                f = f[(s[f].min(1) < 0) & (s[f].max(1) > 0)]
                seg = np.array([[v[a][[1 - axis, 2]] + (v[b] - v[a])[[1 - axis, 2]] * s[a] / (s[a] - s[b]) for a, b in zip(t, np.roll(t, -1)) if (s[a] < 0) != (s[b] < 0)] for t in f])
                rows = np.zeros((len(z), len(across)), bool)
                for n, h in enumerate(z):
                    hit = (seg[:, 0, 1] <= h) != (seg[:, 1, 1] <= h)
                    a, b = seg[hit, 0], seg[hit, 1]
                    rows[n] = np.searchsorted(np.sort(a[:, 0] + (h - a[:, 1]) * (b[:, 0] - a[:, 0]) / (b[:, 1] - a[:, 1])), across) % 2
                cut.append(rows)
            tray, top = cut
            start = 0 if kind == "flush" else .1                                  # Drawers are drawn with the lid raised by 0.1
            rise = next(k for k in range(140) if (tray[k:] & top[:len(z) - k]).sum() > 20) * step + start
            want = C.SHAPE[kind]["rise"] + (q["grip"] if kind == "flush" else q["clear"])
            self.assertAlmostEqual(rise, want, delta=.021)


class Note(unittest.TestCase):
    def test_table(self):
        """The note shows the numbers that the program computes."""
        with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "research", "universal", "crossbar_tilt.md"), encoding="utf8") as f:
            note = f.read()
        for line in C.tables():
            self.assertIn(line, note)


if __name__ == "__main__":
    unittest.main()

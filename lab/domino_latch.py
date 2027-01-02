"""Printable model of the falling latch of proofs/FallingLatch.lean.

    py -3 -B lab/domino_latch.py                     checks and sizes, writes nothing
    py -3 -B lab/domino_latch.py FOLDER              the same, then five STL files in FOLDER
    py -3 -B lab/domino_latch.py FOLDER --plate      one more file with all parts on one plate
    options: --cell 12 (size of a cube in mm)  --gap 0.35 (air on each side in mm)

Three dominoes sit in a hollow of eight cubes. The bolt slides right and left. The pawl is the
falling domino. The button comes up from below. Slide the bolt right and the pawl drops behind it.
Push the button up, the pawl rises, and the bolt comes back.

Axes are those of the proof: x to the right, y to the back, z up. The bolt is out at the left and in
at the right. The button is out at the bottom and in at the top. Two things are added to the
dominoes. The bolt has a knob that passes through a slot in the front. The button has a stem that
passes through the floor. Each opening is wider than the knob or stem by more than the play of its
domino, so the walls of the hollow stop a part and the openings never do.

The body is cut at the plane y = cell. Each half prints with its outer face down and without supports.
Four pegs line the halves up and a drop of glue on the pegs holds them. Windows in front and behind
show the pawl. The body stands on feet that are longer than the stem, so the table does not push the
button. The button has weight too. It sinks back when the finger leaves it.

Everything here is a check of digital shapes. NOTHING HAS BEEN PRINTED YET. Friction, bending and
printing errors are not modeled, and neither is the strength of the glued pegs. The pawl needs the
box upright, as in the proof.

The gap may be at most 1/30 of the cell. With more air the pawl soon turns by more than 6 degrees, and
the checks refuse it. A printer that needs 0.5 mm of air can use --cell 15 --gap 0.5.

Needs numpy and manifold3d.
"""
import argparse
import itertools
import math
import struct
from functools import lru_cache
from pathlib import Path

import numpy as np
from manifold3d import Manifold

ROOT = Path(__file__).resolve().parents[1]
BED = 220.0
AIR = 0.02      # parts at rest are lifted by this much, so that touching does not count as overlap
TINY = 1e-6     # mm^3, the largest overlap that counts as none
EDGE = 0.4      # small chamfer on every edge of a moving part
BUTTON_LOW = 0.1  # the top of the resting button lies this much below the floor of the pawl
NAMES = ("body_front", "body_back", "bolt", "button", "pawl")
# Rows send body axes to printer axes. Each is a rotation.
STAND = {
    "body_front": ((1, 0, 0), (0, 0, -1), (0, 1, 0)),   # front face down
    "body_back": ((1, 0, 0), (0, 0, 1), (0, -1, 0)),    # back face down
    "bolt": ((1, 0, 0), (0, 0, 1), (0, -1, 0)),         # back down, knob up
    "button": ((1, 0, 0), (0, 0, -1), (0, 1, 0)),       # front down, stem flat on the bed
    "pawl": ((0, 1, 0), (0, 0, 1), (1, 0, 0)),          # on its side
}


def box(lo, hi):
    return Manifold.cube([b - a for a, b in zip(lo, hi)]).translate(lo)


def block(lo, hi, chamfer):
    """A box. chamfer(i, si, j, sj) is the cut on the edge between side si of axis i and sj of j."""
    m = box(lo, hi)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        for si, sj in itertools.product((-1, 1), repeat=2):
            k = chamfer(i, si, j, sj)
            if k:
                corner = si * (hi if si > 0 else lo)[i] + sj * (hi if sj > 0 else lo)[j]
                n = [0.0, 0.0, 0.0]
                n[i], n[j] = -si / math.sqrt(2), -sj / math.sqrt(2)
                m = m.trim_by_plane(n, -(corner - k) / math.sqrt(2))
    return m


class Latch:
    def __init__(self, cell=12.0, gap=0.35):
        if not (10 <= cell <= 30 and 0.2 <= gap <= cell / 30):
            raise ValueError("use a cell of 10 to 30 mm and a gap from 0.2 mm to 1/30 of the cell")
        self.cell, self.gap = c, g = float(cell), float(gap)
        self.wall = w = 0.4 * c
        self.chamfer = k = 2 * g + 0.3      # a turned pawl leans out by about two gaps
        self.room = m = 2 * g + 0.2         # air around knob and stem, more than any play
        self.height = h = c - 2 * g         # bolt and pawl, both rest on the floor
        self.reach = c + 2 * g + 1.3    # the stem stands out this far and never sinks into the floor
        self.foot = self.reach + 1.5
        self.floor = -2 * c - w
        self.knob = (0.6 * c, 0.45 * c)     # width and height
        self.stem = (0.45 * c, 0.65 * c)    # width and depth
        self.window = 0.21 * c              # rim beside the windows
        self.peg = (0.42 * c, 0.5 * c, 0.1)  # diameter, length, air around it

        # The pawl. Edges that pass the bolt and the lip run along y and get the large chamfer.
        self.pawl = block((g, g, 0), (c - g, 2 * c - g, h), lambda i, si, j, sj: k if (i, j) == (0, 2) else EDGE)

        # The bolt. Its left end passes the pawl and the button.
        bolt = block((g, g, 0), (2 * c - g, c - g, h), lambda i, si, j, sj: k if (i, si) == (0, -1) else EDGE)
        a, b = self.knob
        self.bolt = bolt + block((1.5 * c - a / 2, -w - 0.75 * c, h / 2 - b / 2), (1.5 * c + a / 2, 2 * g + 1, h / 2 + b / 2),
                                 lambda i, si, j, sj: 0.8 if (i, si) == (1, -1) or (j, sj) == (1, -1) else 0)

        # The button. The front of the stem lies in the front face of the domino.
        a, b = self.stem
        button = block((g, c + g, -2 * c), (c - g, 2 * c - g, -BUTTON_LOW), lambda *e: EDGE)
        self.button = button + block((c / 2 - a / 2, c + g, self.floor - self.reach), (c / 2 + a / 2, c + g + b, -2 * c + 1),
                                     lambda *e: EDGE)
        self.front, self.back = self._body()
        self.body = self.front + self.back

    def _body(self):
        c, g, w, k, m, z0 = self.cell, self.gap, self.wall, self.chamfer, self.room, self.floor
        right, top = 3 * c + w, 2 * c + w
        seam = lambda side: lambda i, si, j, sj: 0 if (i, si) == (1, side) or (j, sj) == (1, side) else 1.0
        plain = lambda *e: 0.0

        front = block((-w, -w, z0), (right, c, top), seam(1))
        back = block((-w, c, z0), (right, 2 * c + w, top), seam(-1))
        # Feet: two thin posts at the left leave space for a finger, one block stands at the right.
        low = z0 - self.foot
        front += block((-w, -w, low), (0, 0, z0 + 2), seam(0)) + block((2 * c, -w, low), (right, c, z0 + 2), seam(1))
        back += block((-w, 2 * c, low), (0, 2 * c + w, z0 + 2), seam(0)) + block((2 * c, c, low), (right, 2 * c + w, z0 + 2), seam(-1))

        # The hollow of eight cubes, and a chamfer on the lip that the pawl passes.
        front -= box((0, 0, 0), (c, c + 1, 2 * c)) + box((0, 0, 0), (3 * c, c + 1, c))
        front -= Manifold.hull_points(np.array([(x, y, z) for y in (0, c + 1) for x, z in
                                                ((c - 0.1, c - 0.1), (c + k, c - 0.1), (c + k, c), (c, c + k), (c - 0.1, c + k))]))
        back -= box((0, c - 1, -2 * c), (c, 2 * c, 2 * c))

        # Openings: window and slot in front, window behind, notch in the floor for the stem.
        r = self.window
        front -= box((r, -w - 1, r), (c - r, 1, 2 * c - r))
        a, b = self.knob
        zc = self.height / 2
        front -= box((1.5 * c - a / 2 - m, -w - 1, zc - b / 2 - m), (2.5 * c + a / 2 + m, 1, zc + b / 2 + m))
        back -= box((r, 2 * c - 1, -c), (c - r, 2 * c + w + 1, 2 * c - r))
        a, b = self.stem
        back -= box((c / 2 - a / 2 - m, c - 1, z0 - 1), (c / 2 + a / 2 + m, c + g + b + m, -2 * c + 1))
        self.openings = {"front window": c - 2 * r, "knob slot": self.knob[1] + 2 * m,
                         "back window": c - 2 * r, "stem notch": a + 2 * m}

        d, length, air = self.peg
        turn = lambda p, x, y, z: p.rotate([-90, 0, 0]).translate([x, y, z])    # points to +y
        for x, z in ((1.5, -1.6), (2.75, -0.6), (1.65, 1.7), (2.75, 1.7)):
            shaft = Manifold.cylinder(length + 0.2, d / 2, d / 2, 48) ^ Manifold.cylinder(length + 0.2, d / 2 + length + 0.2 - 0.6, d / 2 - 0.6, 48)
            front += turn(shaft, x * c, c - 0.2, z * c)
            back -= turn(Manifold.cylinder(length + 1.6, d / 2 + air, d / 2 + air, 48), x * c, c - 1, z * c)
        return front, back

    # Where the parts are. bolt and button are the travel of the hand, 0 is out and cell is in.
    def rest(self, bolt, button):
        """Height at which the pawl comes to rest."""
        up = [0.0, button - BUTTON_LOW]
        if bolt + self.gap < self.cell - self.gap:
            up.append(self.height)
        return max(up)

    def placed(self, bolt=0.0, button=0.0, pawl=None):
        pawl = self.rest(bolt, button) if pawl is None else pawl
        return {"body": self.body, "bolt": self.bolt.translate([bolt, 0, AIR]),
                "button": self.button.translate([0, 0, button + AIR]), "pawl": self.pawl.translate([0, 0, pawl + 2 * AIR])}

    def parts(self):
        return dict(zip(NAMES, (self.front, self.back, self.bolt, self.button, self.pawl)))

    def for_printing(self):
        out = {}
        for name, m in self.parts().items():
            m = m.transform(np.hstack([np.array(STAND[name], float), np.zeros((3, 1))]))
            lo = m.bounding_box()[:3]
            out[name] = m.translate([-v for v in lo])
        return out


# ---------------------------------------------------------------- checks

def need(ok, text):
    if not ok:
        raise AssertionError(text)


def overlap(a, b):
    return max(0.0, (a ^ b).volume())


def clash(placed):
    """The largest overlap of two parts, in mm^3."""
    return max(overlap(placed[p], placed[q]) for p, q in itertools.combinations(placed, 2))


def soup(m):
    """Triangles as an array n x 3 x 3 in a fixed order."""
    mesh = m.to_mesh()
    tri = np.asarray(mesh.vert_properties, np.float32)[:, :3][np.asarray(mesh.tri_verts)] + np.float32(0)
    first = [min(range(3), key=lambda i: tuple(t[i])) for t in tri]
    tri = np.array([np.roll(t, -i, axis=0) for t, i in zip(tri, first)])
    return tri[np.lexsort(tri.reshape(-1, 9).T[::-1])]


def closed(tri):
    """Every edge is used once in each direction, no triangle is flat, and the solid is one piece.

    Returns the volume. This reads only coordinates, so it also serves for a file that was written."""
    ids, parent, edges = {}, [], set()

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for t in tri:
        v = []
        for p in map(tuple, t.tolist()):
            if p not in ids:
                ids[p] = len(parent)
                parent.append(ids[p])
            v.append(ids[p])
        need(len(set(v)) == 3, "a triangle has two equal corners")
        for a, b in zip(v, v[1:] + v[:1]):
            need((a, b) not in edges, "an edge is used twice in one direction")
            edges.add((a, b))
            parent[find(a)] = find(b)
    need(all((b, a) in edges for a, b in edges), "the mesh is open")
    need(len({find(a) for a in range(len(parent))}) == 1, "the mesh has several pieces")
    t = np.asarray(tri, float)
    volume = float(np.einsum("ij,ij->i", t[:, 0], np.cross(t[:, 1], t[:, 2])).sum() / 6)
    need(volume > 0, "the mesh is inside out")
    return volume


def check_meshes(latch):
    return {name: closed(soup(m)) for name, m in latch.parts().items()}


def check_printing(latch):
    """Sizes on the bed. No face may lean out by more than 45 degrees except on the bed."""
    sizes = {}
    for name, m in latch.for_printing().items():
        lo, hi = np.split(np.array(m.bounding_box()), 2)
        need(max(hi - lo) <= BED, name + " does not fit the bed")
        t = soup(m).astype(float)
        n = np.cross(t[:, 1] - t[:, 0], t[:, 2] - t[:, 0])
        area = np.linalg.norm(n, axis=1)
        steep = (n[:, 2] < -(math.sqrt(0.5) + 0.01) * area) & (t[:, :, 2].max(axis=1) > 0.01) & (area > 1e-6)
        need(not steep.any(), name + " needs supports")
        need((n[:, 2] < -0.99 * area)[t[:, :, 2].max(axis=1) < 0.01].any(), name + " has no flat foot")
        sizes[name] = tuple(float(v) for v in hi - lo)
    return sizes


def moves(latch, steps=24):
    """Every move the theorem allows, as a list of positions of bolt and button."""
    c, line = latch.cell, [i / steps for i in range(steps + 1)]
    return {"bolt in, button out": [(c * t, 0) for t in line],
            "bolt in, button in": [(c * t, c) for t in line],
            "bolt out, button in": [(c - c * t, c) for t in line],
            "button in, bolt out": [(0, c * t) for t in line],
            "button in, bolt in": [(c, c * t) for t in line],
            "button out, bolt out": [(0, c - c * t) for t in line],
            "button out, bolt in": [(c, c - c * t) for t in line]}


def check_moves(latch, steps=24):
    """No two parts overlap at rest, along a move, or while the pawl falls. Returns poses tried."""
    c, tried = latch.cell, 0
    for bolt, button in itertools.product((0, c), repeat=2):
        need(clash(latch.placed(bolt, button)) < TINY, f"parts overlap at rest {bolt, button}")
        tried += 1
    for name, path in moves(latch, steps).items():
        for bolt, button in path:
            need(clash(latch.placed(bolt, button)) < TINY, f"parts overlap in the move {name} at {bolt, button}")
            tried += 1
    for i in range(steps + 1):      # the fall behind the bolt
        need(clash(latch.placed(c, 0, latch.height * i / steps)) < TINY, "the pawl hits something while it falls")
        tried += 1
    return tried


def check_block(latch, steps=48):
    """The bolt cannot come back while the pawl is down.

    The worst case is taken: the pawl leans on the left wall and the bolt starts at the right end.
    Returns how far the bolt can rattle, how much of its way stays closed, and the size of the faces
    that meet."""
    c, g = latch.cell, latch.gap
    pawl = latch.pawl.translate([-g, 0, 2 * AIR])
    hit = lambda x: overlap(latch.bolt.translate([x, 0, AIR]), pawl) > TINY
    need(not hit(c + g) and hit(0), "the block does not start open and end closed")
    free, stop = c + g, 0.0
    while free - stop > 1e-4:
        mid = (free + stop) / 2
        free, stop = (free, mid) if hit(mid) else (mid, stop)
    for i in range(steps):
        need(hit(stop * i / steps), "the block opens again on the way")
    rattle = c + g - free
    need(rattle <= 4 * g + 0.01, "the bolt rattles too far")
    k = latch.chamfer       # the flat faces that meet, without their chamfers
    high, wide = latch.height - 2 * k, c - 2 * g - EDGE - k
    need(min(high, wide) >= 0.6 * c, "the faces that block are too small")
    return {"rattle": rattle, "closed": free, "high": high, "wide": wide}


def check_replay(latch, steps=24):
    """Play the latch on the meshes alone and compare with the theorem.

    The hand moves the bolt or the button by one small step and may lift the pawl by one step with it.
    Then the pawl falls step by step while it can. From each of the four rests this finds every rest
    that can be reached by moving one hand part. Returns the moves found and how high the button has
    to come before the bolt is free."""
    c = latch.cell
    d = c / steps
    body, n = latch.body, range(steps + 1)

    @lru_cache(None)
    def bolt_pawl(x, z):
        return overlap(latch.bolt.translate([x * d, 0, AIR]), latch.pawl.translate([0, 0, z * d + 2 * AIR])) < TINY

    @lru_cache(None)
    def pawl_button(rel):
        return overlap(latch.pawl.translate([0, 0, rel * d + 2 * AIR]), latch.button.translate([0, 0, AIR])) < TINY

    @lru_cache(None)
    def bolt_button(x, b):
        return overlap(latch.bolt.translate([x * d, 0, AIR]), latch.button.translate([0, 0, b * d + AIR])) < TINY

    @lru_cache(None)
    def in_body(part, i):
        shift = [i * d, 0, AIR] if part == "bolt" else [0, 0, i * d + 2 * AIR]
        return overlap(getattr(latch, part).translate(shift), body) < TINY

    def ok(x, b, z):
        return (x in n and b in n and z in n and in_body("bolt", x) and in_body("button", b) and in_body("pawl", z)
                and bolt_pawl(x, z) and pawl_button(z - b) and bolt_button(x, b))

    def fall(x, b, z):
        while ok(x, b, z - 1):
            z -= 1
        return x, b, z

    def reach(start, free):
        seen, todo = {start}, [start]
        while todo:
            x, b, z = todo.pop()
            for s in (-1, 1):
                p, q = (x + s, b) if free == "bolt" else (x, b + s)
                for up in (z, z + 1):
                    if ok(p, q, up):
                        new = fall(p, q, up)
                        if new not in seen:
                            seen.add(new)
                            todo.append(new)
                        break
        return seen

    ends = (0, steps)
    rest = {}
    for x, b in itertools.product(ends, repeat=2):
        high = [z for z in n if ok(x, b, z)]
        need(high, "a rest of the theorem does not fit")
        need(high == list(range(high[0], high[-1] + 1)), "the pawl can rest in two places")
        rest[x, b] = (x, b, high[0])
        need((high[0] * d < 0.1) == (x == steps and b == 0), "the pawl is down in the wrong rest")
    found = set()
    for (x, b), start in rest.items():
        for part in ("bolt", "button"):
            for p, q, z in reach(start, part):
                if (p, q) != (x, b) and p in ends and q in ends:
                    need((p, q, z) == rest[p, q], "the pawl stops at a wrong height")
                    found.add(((x // steps, b // steps), (p // steps, q // steps)))
    want = {((x, b), (1 - x, b)) for x in (0, 1) for b in (0, 1) if not (x == 1 and b == 0)}
    want |= {((x, b), (x, 1 - b)) for x in (0, 1) for b in (0, 1)}
    need(found == want, f"the meshes play other moves than the theorem: {sorted(found ^ want)}")

    lift = next(b for b in n if any(p == 0 for p, _, _ in reach(fall(steps, b, next(z for z in n if ok(steps, b, z))), "bolt")))
    return found, lift * d


def check_knobs(latch):
    """Knob and stem never touch the body before the domino itself does. All corners of the play."""
    c, g, e = latch.cell, latch.gap, 0.01
    least = math.inf
    knob = latch.bolt.trim_by_plane([0, -1, 0], -(g - 0.001) + 0.0)
    stem = latch.button.trim_by_plane([0, 0, -1], 2 * c + 0.001)
    for x in (-g + e, c + g - e):
        for y in (-g + e, g - e):
            for z in (e, 2 * g - e):
                need(overlap(latch.bolt.translate([x, y, z]), latch.body) < TINY, "the knob stops the bolt too early")
                least = min(least, knob.translate([x, 0, z]).min_gap(latch.body, 5))
    for z in (e, c + 2 * g - e):
        for x in (-g + e, g - e):
            for y in (-g + e, g - e):
                need(overlap(latch.button.translate([x, y, z]), latch.body) < TINY, "the stem stops the button too early")
                if y > 0:       # towards the front the stem and the domino share one face
                    least = min(least, stem.translate([x, y, z]).min_gap(latch.back, 5))
    need(least > 0.1, "a knob rubs on its opening")
    out = latch.button.bounding_box()[2]
    need(out > latch.floor - latch.foot + 1, "the table pushes the button")
    need(out + c + 2 * g < latch.floor - 1, "the button vanishes in the floor before it is in")
    return least


def check_kept(latch):
    """No part leaves the closed body. Each holds a ball that is wider than every opening.

    A ball passes a flat opening only if the opening is at least as wide as the ball."""
    c, g = latch.cell, latch.gap
    ball = c - 2 * g
    r = ball / 2
    # An axis-parallel cube with cut edges still holds the ball when the cut is at most (2 - sqrt 2) r.
    need(max(latch.chamfer, EDGE) <= (2 - math.sqrt(2)) * r, "the chamfers cut the ball")
    widest = max(latch.openings.values())
    need(widest < ball - 1.5, "an opening is too wide")
    return ball, widest


def turn(a, b, c):
    """Rotation by a about x, b about y and c about z."""
    (sa, sb, sc), (ca, cb, cc) = np.sin((a, b, c)), np.cos((a, b, c))
    return (np.array([[cc, -sc, 0], [sc, cc, 0], [0, 0, 1]]) @ np.array([[cb, 0, sb], [0, 1, 0], [-sb, 0, cb]])
            @ np.array([[1, 0, 0], [0, ca, -sa], [0, sa, ca]]))


def points(m):
    return np.asarray(m.to_mesh().vert_properties, float)[:, :3]


def check_pawl(latch, steps=24, grid=12, top=6.0):
    """Air around the falling pawl, and how far its guides let it turn.

    The side walls always stand beside the back half of the pawl, and the front and back walls always
    hold its full length. So the width of the turned back half stays within one cell and the length of
    the turned pawl within two."""
    c, g, h = latch.cell, latch.gap, latch.height
    air = min(latch.pawl.translate([0, 0, g + (h - g) * i / steps]).min_gap(latch.body, 5) for i in range(steps + 1))
    beside = min(latch.pawl.translate([0, 0, g + (h - g) * i / steps]).min_gap(latch.bolt.translate([c, 0, 0]), 5) for i in range(steps + 1))
    need(air > g - 0.001 and beside > 2 * g - 0.001, "the pawl has too little air")

    mid = np.array([c / 2, c, h / 2])
    whole = points(latch.pawl) - mid
    rear = points(latch.pawl.trim_by_plane([0, 1, 0], c + 1.5)) - mid
    fits = lambda r: np.ptp(whole @ r[1]) <= 2 * c and np.ptp(rear @ r[0]) <= c

    def limit(axis):
        lo, hi = 0.0, math.radians(45)
        ang = [0.0, 0.0, 0.0]
        for i in range(1, 451):     # first angle that no longer fits, so that no jump is made
            ang[axis] = math.radians(i / 10)
            if not fits(turn(*ang)):
                hi, lo = ang[axis], math.radians((i - 1) / 10)
                break
        else:
            raise AssertionError("the pawl can turn freely")
        while hi - lo > 1e-6:
            ang[axis] = (lo + hi) / 2
            lo, hi = (ang[axis], hi) if fits(turn(*ang)) else (lo, ang[axis])
        return hi

    single = [limit(i) for i in range(3)]
    line = np.radians(np.linspace(-top, top, 2 * grid + 1))
    mixed = np.zeros(3)
    for v in itertools.product(line, repeat=3):
        if fits(turn(*v)):
            mixed = np.maximum(mixed, np.abs(v))
    need(mixed.max() < math.radians(top) - 1e-9, "the pawl turns too far")

    # Turned flat on the floor, the front of the pawl leans out to the right, past the lip it has to
    # pass on the way up. The chamfer has to be larger.
    # It may also stand forward by one gap, which leaves less of it between the side walls.
    outline = np.array([(x, y - g) for x, y, _ in points(latch.pawl)]) - mid[:2]
    lean = 0.0
    for a in np.linspace(0, single[2], 200):
        s, t = math.sin(a), math.cos(a)
        q = outline @ np.array([[t, s], [-s, t]])
        # the left wall holds the back of the pawl, so push it as far right as the right wall allows
        edge = []
        order = outline[np.argsort(np.arctan2(outline[:, 1], outline[:, 0]))] @ np.array([[t, s], [-s, t]])
        for p, r in zip(order, np.roll(order, -1, axis=0)):
            if p[1] >= 0:
                edge.append(p[0])
            if p[1] * r[1] < 0:
                edge.append(p[0] + (r[0] - p[0]) * p[1] / (p[1] - r[1]))
        if max(edge) - min(edge) <= c:
            lean = max(lean, q[:, 0].max() - max(edge))
    need(lean < latch.chamfer - 0.1, "a turned pawl catches on the lip")

    # Lifted at its back half, the pawl may hang down in front. The bolt has to pass below it.
    sag = (c - g - EDGE) * math.sin(single[0])
    low = c - BUTTON_LOW - sag - h
    need(-low < latch.chamfer - 0.1, "a hanging pawl stops the bolt")
    spare = 2 * c - h - (c - BUTTON_LOW)
    need(spare > g, "the pawl hits the ceiling before the button is in")

    # Two opposite corners wedge only if friction exceeds tall / (2 * off), where off is how far from
    # the middle the force acts. The weight acts in the middle. The button acts at most at its back.
    tall = (h - 2 * EDGE) * math.cos(single[0]) - (2 * c - 2 * g) * math.sin(single[0])
    return {"air": air, "beside": beside, "turn": [math.degrees(v) for v in single],
            "mixed": [math.degrees(v) for v in mixed], "lean": lean, "sag": sag, "low": low, "spare": spare,
            "friction": tall / (2 * (c - g - EDGE))}


def check_assembly(latch, steps=16):
    """Bolt, pawl and button go into the front half from behind, one after the other, then the back half."""
    far = 2.6 * latch.cell + 2 * latch.wall
    at = latch.placed(0, 0)
    for i in range(steps + 1):
        s = [0, far * (1 - i / steps), 0]
        need(overlap(at["bolt"].translate(s), latch.front) < TINY, "the bolt does not go in")
        need(max(overlap(at["pawl"].translate(s), q) for q in (latch.front, at["bolt"])) < TINY, "the pawl does not go in")
        need(max(overlap(at["button"].translate(s), q) for q in (latch.front, at["pawl"])) < TINY, "the button does not go in")
        need(max(overlap(latch.back.translate(s), q) for q in (latch.front, at["bolt"], at["pawl"], at["button"])) < TINY,
             "the back half does not close")


def check(latch):
    found, lift = check_replay(latch)
    need(len(latch.body.decompose()) == 1, "the body is not one piece when closed")
    check_assembly(latch)
    return {"volume": check_meshes(latch), "sizes": check_printing(latch), "poses": check_moves(latch),
            "block": check_block(latch), "moves": found, "lift": lift, "knobs": check_knobs(latch),
            "kept": check_kept(latch), "pawl": check_pawl(latch)}


# ---------------------------------------------------------------- files and text

def stl(m):
    tri = soup(m)
    n = np.cross(tri[:, 1] - tri[:, 0], tri[:, 2] - tri[:, 0]).astype(float)
    n = (n / np.maximum(np.linalg.norm(n, axis=1, keepdims=True), 1e-12)).astype("<f4")
    rows = np.zeros(len(tri), np.dtype([("n", "<f4", 3), ("t", "<f4", (3, 3)), ("a", "<u2")]))
    rows["n"], rows["t"] = n, tri
    return b"falling latch, millimetres".ljust(80) + struct.pack("<I", len(tri)) + rows.tobytes()


def plate(latch, space=6.0):
    """All parts in one row after the other, with space between them."""
    out, x, y, deep, sizes = Manifold(), 0.0, 0.0, 0.0, []
    for m in latch.for_printing().values():
        w, d = m.bounding_box()[3:5]
        if x and x + w > BED - 20:
            x, y, deep = 0.0, y + deep + space, 0.0
        out += m.translate([x, y, 0])
        x, deep = x + w + space, max(deep, d)
    need(max(out.bounding_box()[3:5]) <= BED, "the plate does not fit the bed")
    return out


def write(latch, folder, with_plate=False):
    folder = Path(folder).resolve()
    if folder == ROOT or ROOT in folder.parents:
        raise ValueError("choose a folder outside the repository")
    folder.mkdir(parents=True, exist_ok=True)
    files = dict(latch.for_printing())
    if with_plate:
        files["plate"] = plate(latch)
    for name, m in files.items():
        (folder / f"latch_{name}.stl").write_bytes(stl(m))
    return [folder / f"latch_{name}.stl" for name in files]


def report(latch, r):
    c, lo, hi = latch.cell, *np.split(np.array(latch.body.bounding_box()), 2)
    w, d, h = hi - lo
    p, b = r["pawl"], r["block"]
    print(f"Falling latch, cell {c:g} mm, gap {latch.gap:g} mm on each side")
    print(f"Closed body {w:.1f} x {d:.1f} x {h:.1f} mm, feet included. The knob stands out {0.75 * c:.1f} mm.\n")
    print(f"{'part':<12}{'on the bed, mm':>24}{'solid, cm3':>12}")
    for name in NAMES:
        x, y, z = r["sizes"][name]
        print(f"{name:<12}{f'{x:.1f} x {y:.1f} x {z:.1f}':>24}{r['volume'][name] / 1000:>12.1f}")
    print(f"\nMeshes     closed, one piece each, no supports needed, all fit a {BED:g} mm bed")
    print(f"Moves      no overlap in {r['poses']} poses. Played on the meshes, the four rests and the")
    print(f"           {len(r['moves'])} moves between them are those of the theorem")
    print(f"Blocked    pawl down: the bolt rattles at most {b['rattle']:.2f} mm, the other {b['closed']:.1f} mm stay closed.")
    print(f"           The faces that meet are {b['high']:.1f} mm high and {b['wide']:.1f} mm wide")
    print(f"Release    the bolt is free once the button is up {r['lift']:.1f} of {c:g} mm")
    print(f"Pawl       air {p['air']:.2f} mm to every wall and {p['beside']:.2f} mm to the bolt while it falls")
    print("           turns at most " + ", ".join(f"{v:.1f}" for v in p["turn"]) + " degrees about x, y, z alone, and "
          + ", ".join(f"{v:.1f}" for v in p["mixed"]) + " in any mix tried")
    print(f"           leans out {p['lean']:.2f} mm at the lip, the chamfer is {latch.chamfer:.2f} mm")
    print(f"           wedges under an off-center push only with friction above {p['friction']:.2f}")
    print(f"Knobs      at least {r['knobs']:.2f} mm of air when a domino touches its wall")
    print(f"Kept in    each part holds a ball of {r['kept'][0]:.1f} mm, the widest opening has {r['kept'][1]:.1f} mm")
    print("\nThese are checks of digital shapes. Nothing has been printed yet.")


def main():
    ap = argparse.ArgumentParser(description="Printable model of the falling latch")
    ap.add_argument("folder", nargs="?", help="where to write the STL files, outside the repository")
    ap.add_argument("--cell", type=float, default=12.0, help="size of a cube in mm")
    ap.add_argument("--gap", type=float, default=0.35, help="air on each side in mm")
    ap.add_argument("--plate", action="store_true", help="also write all parts on one plate")
    a = ap.parse_args()
    latch = Latch(a.cell, a.gap)
    report(latch, check(latch))
    if a.folder:
        print("\nWritten:")
        for path in write(latch, a.folder, a.plate):
            print(" ", path)
        print("To build, hold the front half with its open side up. Put the bolt in with the knob through the")
        print("slot, at the end below the tall window. Put the pawl beside it in the shaft, above the bolt when")
        print("the box stands. Lay the button on the flat part with its stem past the floor. Put a little glue")
        print("on the pegs only and close the box with the back half.")


if __name__ == "__main__":
    main()

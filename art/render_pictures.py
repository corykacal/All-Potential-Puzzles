"""Render the larger pictures: lettering, banner, social card, four research puzzles and the moving Relay.

From the repository root, with Node on PATH and Blender 5.2:

    blender -b --factory-startup -noaudio --python-exit-code 1 --python art/render_pictures.py
    ... --python art/render_pictures.py -- ferry crescent words kit banner social relay

Add --keep FOLDER to save the plain renders there and reuse them on the next run.
The research puzzles are built from the numbers in their notes, in millimetres or cells.
"""
import json
import math
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT/"art"))
from render_workshop_icons import build  # noqa: E402
from studio import Paints, lettering, place, shoot, solid, studio  # noqa: E402
from style import (DARK, LIGHT, dither, grow, letters, over, raised, read_png, save_gif, save_png,  # noqa: E402
                   scene, shrink, table, window, write)

SHARP = 3       # render pixels along one art pixel


# Solids ----------------------------------------------------------------------
def cells(where, gap=.03):
    """Outer faces of a union of unit cells, drawn in by half a gap."""
    filled, vertices, faces, index = {tuple(c) for c in where}, [], [], {}

    def corner(cell, sign):
        # Move a corner toward the fuller side along each axis.
        key = tuple(c + (s > 0) for c, s in zip(cell, sign))
        around = [tuple(k - 1 + b for k, b in zip(key, bits)) in filled for bits in np.ndindex(2, 2, 2)]
        move = [0, 0, 0]
        for axis in range(3):
            below = sum(a for a, bits in zip(around, np.ndindex(2, 2, 2)) if bits[axis] == 0)
            above = sum(a for a, bits in zip(around, np.ndindex(2, 2, 2)) if bits[axis] == 1)
            move[axis] = (above > below) - (above < below)
        if key not in index:
            index[key] = len(vertices)
            vertices.append([k + m*gap/2 for k, m in zip(key, move)])
        return index[key]
    for cell in sorted(filled):
        for axis in range(3):
            for side in (-1, 1):
                other = list(cell)
                other[axis] += side
                if tuple(other) in filled:
                    continue
                u, v = (axis + 1) % 3, (axis + 2) % 3
                loop = []
                for a, b in ((-1, -1), (1, -1), (1, 1), (-1, 1))[::side]:
                    sign = [0, 0, 0]
                    sign[axis], sign[u], sign[v] = side, a, b
                    loop.append(corner(cell, sign))
                faces.append(loop)
    return vertices, faces


def slab(x, y, z, w, d, h):
    """A box from its low corner."""
    v = [(x + w*i, y + d*j, z + h*k) for k in (0, 1) for j in (0, 1) for i in (0, 1)]
    return v, [(0, 2, 3, 1), (4, 5, 7, 6), (0, 1, 5, 4), (2, 6, 7, 3), (0, 4, 6, 2), (1, 3, 7, 5)]


def turned_solid(profile, n=72, at=(0, 0)):
    """Revolve (radius, height) points, listed from the bottom to the top."""
    ring = [(math.cos(2*math.pi*i/n), math.sin(2*math.pi*i/n)) for i in range(n)]
    v = [(at[0] + r*c, at[1] + r*s, z) for r, z in profile for c, s in ring]
    f = [(k*n + i, k*n + (i+1) % n, (k+1)*n + (i+1) % n, (k+1)*n + i)
         for k in range(len(profile) - 1) for i in range(n)]
    return v, f + [tuple(range(n))[::-1], tuple(range((len(profile)-1)*n, len(profile)*n))]


def puck(at, z, radius, height, paint, edge):
    """A turned disc with two shallow rings in its face."""
    r, h = radius, height
    part = solid(*turned_solid([(r-edge, z), (r, z+edge), (r, z+h-edge), (r-edge, z+h), (.8*r, z+h), (.76*r, z+h-edge),
                                (.72*r, z+h), (.42*r, z+h), (.38*r, z+h-edge), (.34*r, z+h)], at=at), paint)
    for face in part.data.polygons:
        face.use_smooth = len(face.vertices) == 4 and abs(face.normal.z) < .5
    return part


# The research puzzles --------------------------------------------------------
def breakwater():
    """The one 5 × 5 filter that holds after losing any post. See research/puzzles/breakwater.md."""
    paint, pitch = Paints(), 20
    grid = [row.split() for row in ("A A B B C", "D D E E C", "F F . G G", "H H I I J", "K K L L J")]
    spot = {}
    for y, row in enumerate(grid):
        for x, letter in enumerate(row):
            spot.setdefault(letter, []).append(((x-2)*pitch, (2-y)*pitch))
    parts = [solid(*slab(-52, -52, -5, 104, 104, 4.9), paint["tray"])]
    for letter, pair in spot.items():
        xs, ys = zip(*pair)
        flat = ys[0] == ys[-1]
        parts.append(solid(*slab(min(xs)-9.7, min(ys)-9.7, 0, max(xs)-min(xs)+19.4, max(ys)-min(ys)+19.4, 3),
                           paint["tray" if letter == "." else "sky" if flat else "blue"]))
        if letter != ".":
            at = (sum(xs)/2, sum(ys)/2)
            post = solid(*turned_solid([(6, 3), (6, 23), (5, 24)], at=at), paint["white"])
            for face in post.data.polygons:
                face.use_smooth = len(face.vertices) == 4
            parts.append(post)
    parts.append(puck((0, 0), 3.2, 12, 9, paint["yellow"], .7))
    parts.append(puck((79, -32), -5, 14.6, 9, paint["red"], .7))
    return parts, (50, 0, -24)


def false_twin():
    """Packing A of research/puzzles/false_twin.md, with pieces 2 and 3 moved along +x together."""
    paint = Paints()
    shape = [(0, 0, 0), (0, 1, 0), (0, 2, 0), (1, 2, 0), (0, 0, 1), (1, 2, 1), (1, 3, 1), (2, 3, 1)]
    fits = [lambda x, y, z: (x, y, z), lambda x, y, z: (x, 3-y, 1-z),
            lambda x, y, z: (3-x, y, 1-z), lambda x, y, z: (3-x, 3-y, z)]
    seen, parts = set(), []
    for i, fit in enumerate(fits):
        where = {fit(*c) for c in shape}
        assert len(where) == 8 and not where & seen
        seen |= where
        v, f = cells(where)
        parts.append(solid([(x + 2.35*(i > 1), y, z) for x, y, z in v], f, paint[("red", "yellow", "teal", "blue")[i]]))
    assert len(seen) == 32
    return parts, (30, 0, -30)


def ferry():
    """The key lifted from the one packing of research/puzzles/ferry.md that lets it change berths."""
    paint = Paints()
    grid = ["OO..A", "OO..A", "LLT.A", "LDTTB", "LDTBB"]
    key = [(2, 0), (3, 0), (2, 1), (3, 1), (3, 2)]
    coats = {"O": "red", "A": "sky", "L": "green", "D": "orange", "T": "purple", "B": "blue"}
    parts = [solid(*slab(-.06, -.06, -.16, 5.12, 5.12, .14), paint["tray"])]
    for x, y, w, d in ((-.22, -.22, 5.44, .16), (-.22, 5.06, 5.44, .16), (-.22, -.06, .16, 5.12), (5.06, -.06, .16, 5.12)):
        parts.append(solid(*slab(x, y, -.16, w, d, .62), paint["tray"]))
    for letter, coat in coats.items():
        where = [(x, 4-y, 0) for y, row in enumerate(grid) for x, c in enumerate(row) if c == letter]
        v, f = cells(where, .05)
        parts.append(solid([(x, y, z*.62) for x, y, z in v], f, paint[coat]))
    for x, y in key:
        assert grid[y][x] == "."
    v, f = cells([(x, 4-y, 0) for x, y in key], .05)
    parts.append(solid([(x + .35, y + .2, z*.62 + 1.7) for x, y, z in v], f, paint["yellow"]))
    return parts, (50, 0, -26)


def crescent():
    """Three dials on one axle, with the turning levels and headings of research/tracks/crescent.md."""
    paint = Paints()
    tracks = [  # coat, turning levels, spoke headings in teeth, holes in teeth
        ("teal", (3, 1, 4, 1, 3, 1), (0, 3, 6, 9, 12, 15, 18), (2, 7, 10, 12, 14, 16, 18, 21)),
        ("red", (3, 2, 3, 2, 3, 2), (0, 4, 6, 9, 11, 13, 16), (0, 2, 4, 6, 8, 11, 21)),
        ("blue", (4, 1, 4, 1, 4, 3), (0, 3, 6, 9, 13, 15, 19), (1, 4, 9, 14, 17, 21)),
    ]
    parts, rim, thick, step = [], 62, 5, 36

    def at(level, tooth, side=0):
        r, a = 20 + 7.2*level, math.radians(-20 - 15*tooth)
        return (r*math.cos(a) - side*math.sin(a), r*math.sin(a) + side*math.cos(a))

    def ribbon(points, width, z, coat):
        """One flat band along a polyline, overlapping a little at each joint."""
        v, f = [], []
        for (x0, y0), (x1, y1) in zip(points, points[1:]):
            n = math.hypot(x1 - x0, y1 - y0)
            if n < 1e-6:
                continue
            ux, uy, b = (x1-x0)/n*width/2, (y1-y0)/n*width/2, len(v)
            v += [(x0 - uy - ux*.6, y0 + ux - uy*.6, z), (x0 + uy - ux*.6, y0 - ux - uy*.6, z),
                  (x1 + uy + ux*.6, y1 - ux + uy*.6, z), (x1 - uy + ux*.6, y1 + ux + uy*.6, z)]
            f.append((b, b+1, b+2, b+3))
        parts.append(solid(v, f, paint[coat]))
    for layer, (coat, turns, spokes, holes) in enumerate(tracks):
        z = layer*step
        disc = solid(*turned_solid([(rim-1, z), (rim, z+1), (rim, z+thick-1), (rim-1, z+thick)], 120), paint[coat])
        parts.append(disc)
        levels, path = [0, *turns, 5.95], []
        for k, tooth in enumerate(spokes):
            path.append(at(levels[k], tooth))
            path.append(at(levels[k+1], tooth))
            if k < 6:
                n = max(2, round(3*(spokes[k+1] - tooth)))
                path += [at(levels[k+1], tooth + (spokes[k+1]-tooth)*j/n) for j in range(1, n)]
        ribbon(path, 6.6, z + thick + .1, "white")
        ribbon(path, 4.4, z + thick + .2, "ink")
        for tooth in holes:
            x, y = 13.6*math.cos(math.radians(-20-15*tooth)), 13.6*math.sin(math.radians(-20-15*tooth))
            parts.append(solid(*turned_solid([(1.3, z+thick), (1.3, z+thick+.15)], 16, (x, y)), paint["ink"]))
    top = 2*step + thick
    parts.append(solid(*turned_solid([(6, -3), (6, top+4), (4.5, top+6)], 48), paint["white"], smooth=False))
    x, y = at(0, 0)
    pin = solid(*turned_solid([(1.8, 0), (1.8, top+6), (3.6, top+6.5), (4.2, top+9), (3.4, top+12), (1, top+13)], 32, (x, y)), paint["yellow"])
    pin.data.polygons.foreach_set("use_smooth", [True]*len(pin.data.polygons))
    parts.append(pin)
    return parts, (30, 0, 0)


RESEARCH = {"breakwater": ("Breakwater", breakwater), "crescent": ("Crescent", crescent),
            "false-twin": ("False Twin", false_twin), "ferry": ("Ferry", ferry)}


def research(name, film):
    """A 640 × 464 window, as the research notes have always used."""
    title, make = RESEARCH[name]
    w, h = 306, 200
    stage = studio(w*SHARP, h*SHARP, 2.5, samples=32)
    parts, angles = make()
    place(parts, angles, 2.16, 1.44)
    flat = over(table(w, h), shrink(film(stage), SHARP))
    save_png(ROOT/f"art/{name}.png", grow(window(dither(flat), title)))


# Lettering and the larger pictures ---------------------------------------------
def puzzles(*names):
    found = json.loads(subprocess.check_output(["node", "art/icon_models.js", *names], cwd=ROOT))
    return [found[[m["id"] for m in found].index(name)] for name in names]


def label(image, text, x, y):
    """White pixel text over a picture, with a hard navy shadow."""
    write(image, text, x+1, y+1, (1, 12, 83))
    return write(image, text, x, y, LIGHT)


HEADINGS = {"words": ("Puzzle Workshop", 340, "docs/lettering.png"), "kit": ("Research Kit", 284, "maker/lettering.png")}


def heading(name, film):
    """The title of a web page. It floats in front of the page's own sky."""
    text, w, path = HEADINGS[name]
    h = 60
    stage = studio(w*SHARP, h*SHARP, w/100, samples=32)
    lettering(text, .56, (.04 - w/200, 0, -.11))
    toy, = puzzles("blocks")
    place(build(toy), (26, 0, -28), .62, .5, (w/200 - .34, 0))
    front = shrink(film(stage), SHARP)
    alpha = front[..., 3:]
    save_png(ROOT/path, dither(front[..., :3]/np.maximum(alpha, .01)*255), alpha[..., 0] > .5)


def banner(_, film):
    """The readme's way into the Workshop."""
    w, h = 626, 130
    stage = studio(w*SHARP, h*SHARP, w/100, samples=32)
    lettering("Puzzle Workshop", .74, (-2.95, 0, -.05))
    for model, angles, at, size in zip(puzzles("blocks", "blackout"), ((26, 0, -28), (38, 0, -24)), (1.32, 2.5), (1.24, 1.02)):
        place(build(model), angles, size, 1.14, (at, 0))
    image = dither(over(scene(w, h), shrink(film(stage), SHARP)))
    x, y, wide = 20, 92, letters("Open in your browser").shape[1] + 32
    image[y-1:y+24, x-1:x+wide+1] = DARK
    raised(image, x, y, wide, 23)
    write(image, "Open in your browser", x+16, y+6, DARK)
    label(image, "Design it. Play it. Print it.", x+wide+14, y+6)
    save_png(ROOT/"art/workshop.png", grow(window(image, "Puzzle Workshop")))


def social(_, film):
    """What a link to the site looks like in a chat or a feed, at 1280 × 640."""
    w, h = 626, 270
    stage = studio(w*SHARP, h*SHARP, w/100, samples=32)
    lettering("All Potential", .88, (-2.9, 0, .22))
    lettering("Puzzles", 1.33, (-2.86, 0, -.6))
    relay, = puzzles("relay")
    place(build(relay), (62, -14, -25), 2.75, 2.2, (1.55, 0))
    flat = over(scene(w, h), shrink(film(stage), SHARP))
    save_png(ROOT/"docs/social.png", grow(window(dither(flat), "Puzzle Workshop", "Puzzles you can design, play and print. Free and open source.")))


def relay(_, film):
    """The ring comes off a three-crossing Relay, one caption per move."""
    from mathutils import Matrix
    w, h, sharp = 226, 190, 2
    job = json.loads(subprocess.check_output(["node", "art/relay_frames.js"], cwd=ROOT))
    stage = studio(w*sharp, h*sharp, w/122, samples=20)
    paint, frames = Paints(), job["frames"]

    def ring():
        return solid(job["ring"]["v"], job["ring"]["f"], paint["yellow"], smooth=True)
    at = [Matrix.Translation(f["center"]) @ Matrix.Rotation(f["rotate"], 4, "Z") for f in frames]
    # Frame the whole route once, so that only the ring moves.
    body, ghosts = solid(job["frame"]["v"], job["frame"]["f"], paint["#2f6fe0"], smooth=True), []
    for k in range(0, len(frames), 6):
        ghosts.append(ring())
        ghosts[-1].matrix_world = at[k]
    move = place([body, *ghosts], (54, -8, -22), 1.66, 1.4)
    for ghost in ghosts:
        ghost.hide_render = True
    hoop, back, before, pictures, delays = ring(), table(w, h), None, [], []
    for k, frame in enumerate(frames):
        hoop.matrix_world = move @ at[k]
        flat = over(back, shrink(film(stage, k), sharp))
        if before is not None:      # leave pixels alone unless they really changed
            still = np.abs(flat - before).max(-1) < 3
            flat[still] = before[still]
        before = flat
        pictures.append(grow(window(dither(flat), "Relay", job["captions"][frame["step"]])))
        delays.append(6)
    delays[0], delays[-1] = 130, 220
    save_gif(ROOT/"art/relay.gif", pictures, delays)


JOBS = {**{name: research for name in RESEARCH}, **{name: heading for name in HEADINGS},
        "banner": banner, "social": social, "relay": relay}


def main(arguments):
    keep = arguments[arguments.index("--keep")+1] if "--keep" in arguments else None
    names = [a for a in arguments if a in JOBS]
    with tempfile.TemporaryDirectory() as scratch:
        for name in names or JOBS:
            def film(stage, number=0):
                path = Path(keep or scratch)/f"{name}-{number}.png"
                return read_png(path) if path.exists() else shoot(stage, path)
            JOBS[name](name, film)
            print("Pictured", name, flush=True)


if __name__ == "__main__":
    main(sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else sys.argv[1:])

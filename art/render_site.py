"""Render the website's own pictures: the sky, the title, the toys beside it, the page behind and the button symbols.

From the repository root, with Node on PATH and Blender 5.2:

    blender -b --factory-startup -noaudio --python-exit-code 1 --python art/render_site.py
    ... --python art/render_site.py -- sky page title small toys signs

The title and the toys are transparent, so the page can move each one on its own. They
hold two pixels for each CSS pixel. Everything has a fine grain that shows only up close.
Button symbols have none, so that the controls stay easy to read.
Add --keep FOLDER to save the plain renders there and reuse them on the next run.
"""
import math
import sys
import tempfile
from pathlib import Path

import bpy
import numpy as np
from mathutils import Euler, Matrix, Vector

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT/"art"))
from render_pictures import puzzles  # noqa: E402
from render_workshop_icons import build  # noqa: E402
from studio import Paints, lettering, place, shoot, solid, studio  # noqa: E402
from style import GRAIN, ramp, read_png, save_soft, shrink, stipple  # noqa: E402

SHARP, FINE = 2, 2        # picture pixels in one CSS pixel, and rendered pixels in one of those
TALL = 220               # height of the heading, in CSS pixels. The page may cut some sky off
HORIZON = .60            # where the floor vanishes, as a part of that height
STAND = .62              # the floor lies this far below the horizon where the toys stand
AWAY = 12                # distance from the camera to the toys


# The sky, drawn without Blender -----------------------------------------------
HIGH = [(0, (44, 98, 176)), (.45, (98, 154, 214)), (.8, (168, 205, 233)), (1, (222, 235, 242))]
NEAR = [(0, (224, 233, 240)), (1, (250, 249, 243))]
FAR = [(0, (214, 226, 235)), (1, (122, 163, 206))]
LIT, SHADY = np.array((255, 254, 250)), np.array((150, 172, 202))


def noise(w, h, cell, seed, octaves, wide=1.6):
    """Smooth random heaps about `cell` pixels tall, with finer ones on top. It repeats sideways."""
    rng, total = np.random.default_rng(seed), np.zeros((h, w))

    def along(n, size, count):
        """The four grid lines around each pixel, and how much each one counts."""
        at = np.arange(n)*count/size
        low, t = np.floor(at).astype(int), at % 1
        weight = np.stack([(1-t)**3, 3*t**3 - 6*t*t + 4, -3*t**3 + 3*t*t + 3*t + 1, t**3])/6
        return low + np.arange(4)[:, None], weight
    for k in range(octaves):
        across, down = max(2, round(w/(cell*wide/2**k))), max(1, math.ceil(h/(cell/2**k)))
        grid = rng.random((down + 4, across))
        (i, a), (j, b) = along(w, w, across), along(h, h, h/(cell/2**k))
        rows = sum(grid[:, i[n] % across]*a[n] for n in range(4))
        total += .52**k*sum(rows[j[n]]*b[n][:, None] for n in range(4))
    return (total - total.mean())/total.std()


def heavens(w, h, line, seed, cover, cell=210):
    """Blue above, pale near the horizon, with heaps of cloud lit from the upper left."""
    top = 60                                # drawn and cut off, so the light reaches the top edge
    h, line = h + top, line + top
    y = np.clip(np.arange(h)/line, 0, 1)
    base = np.repeat(ramp(y, HIGH)[:, None], w, 1)
    heaps = noise(w, h, cell, seed, 8, 1.8)
    bend = [noise(w, h, 60, seed + n, 4)*k for n, k in ((1, 7), (2, 6))]
    row, col = np.mgrid[:h, :w]
    heaps = heaps[np.clip(row + bend[1], 0, h-1).astype(int), (col + bend[0]).astype(int) % w]
    thick = np.clip((heaps - cover)/1.1, 0, 1)
    thick = (thick*thick*(3 - 2*thick)*(.96 - .25*y[:, None]))[..., None]
    dark = np.clip((np.roll(heaps, (16, 8), (0, 1)) - heaps*.55)*.34, 0, .55)[..., None]
    return (base*(1 - thick) + (LIT*(1 - dark) + SHADY*dark)*thick)[top:]


def sky(film):
    w, h, fine = 2560, TALL, 4
    line = round(h*HORIZON)
    out = heavens(w, h, line, 6, .45, 150)
    y = (np.arange((h - line)*fine) + .5)/fine
    x = (np.arange(w*fine) + .5)/fine - w/2
    # A tile is .6 units wide on the floor that the toys stand on.
    depth, near = STAND*AWAY/.6*100/y, y/y[-1]
    tiles = (np.floor(x[None]/(.6/STAND*y[:, None]) + .5) + np.floor(depth)[:, None]).astype(int) & 1
    colors = np.where(tiles[..., None] == 1, ramp(near, NEAR)[:, None], ramp(near, FAR)[:, None])
    out[line:] = colors.reshape(h - line, fine, w, fine, 3).mean((1, 3))
    save_soft(ROOT/"docs/sky.png", stipple(out, GRAIN), np.ones((h, w)))


def page(film):
    """Faint cloud behind the windows. It fades into the flat colour that docs/workshop.css names."""
    w, h = 1600, 700
    fade = np.clip(1.6*np.linspace(1, 0, h), 0, 1)[:, None, None]
    fade = fade*fade*(3 - 2*fade)
    out = heavens(w, h, round(h*1.3), 8, -.35)*.24 + np.array((241, 245, 248))*.76
    save_soft(ROOT/"docs/clouds.png", stipple(out*fade + np.array((223, 233, 241))*(1 - fade), 3), np.ones((h, w)))


# Things on the floor ------------------------------------------------------------
def floor():
    """A floor that only shows the shadows on it."""
    bpy.ops.mesh.primitive_plane_add(size=80, location=(0, 0, -STAND))
    bpy.context.object.is_shadow_catcher = True


def stage(w, h=TALL, samples=64):
    """A set as wide as the picture whose horizon and floor match the sky."""
    k = SHARP*FINE
    return studio(w*k, h*k, w/100, samples=samples, lens=AWAY/(w/100), shift=(HORIZON - .5)*h/w)


def finish(pixels, path):
    """Add the grain and tint the shadows blue, as they are under an open sky."""
    front = shrink(pixels, FINE)
    alpha = front[..., 3]
    rgb = front[..., :3]/np.maximum(alpha, .004)[..., None]*255
    shadow = rgb.max(-1) < 14
    # The shadow thins out before the picture ends, so that no edge shows on the floor.
    w = alpha.shape[1]
    ends = np.clip(np.minimum(np.arange(w), np.arange(w)[::-1])/(w*.07), 0, 1)
    save_soft(ROOT/path, np.where(shadow[..., None], (24, 44, 92), stipple(rgb, GRAIN)), np.where(shadow, alpha*ends, alpha))


def made(kind, paint, at, smooth=True, turn=(0, 0, 0), **options):
    """A plain solid from Blender's own set, standing where it is told."""
    getattr(bpy.ops.mesh, f"primitive_{kind}_add")(location=at, rotation=turn, **options)
    part = bpy.context.object
    part.data.materials.append(paint)
    if smooth:
        for face in part.data.polygons:
            face.use_smooth = len(face.vertices) < 5
    return part


def extrude(outline, depth, paint, at=(0, 0, 0), turn=(math.pi/2, 0, 0), smooth=False):
    """A flat outline with thickness. It faces the camera unless turned."""
    if sum(x*v - y*u for (x, y), (u, v) in zip(outline, outline[1:] + outline[:1])) < 0:
        outline = outline[::-1]
    n = len(outline)
    points = [(x, y, z) for z in (-depth/2, depth/2) for x, y in outline]
    faces = [tuple(reversed(range(n))), tuple(range(n, 2*n))] + [(i, (i+1) % n, (i+1) % n + n, i + n) for i in range(n)]
    part = solid(points, faces, paint)
    part.matrix_world = Matrix.Translation(at) @ Euler(turn).to_matrix().to_4x4()
    return part


def arc(radius, start, stop, steps=40, at=(0, 0)):
    return [(at[0] + radius*math.cos(start + (stop-start)*i/steps), at[1] + radius*math.sin(start + (stop-start)*i/steps))
            for i in range(steps + 1)]


def title(film):
    scene = stage(640)
    floor()
    lettering("All Potential Puzzles", .42, (-3.06, 0, .64), squeeze=.86, depth=.13)
    lettering("Puzzle Workshop", 1.3, (-3.08, 0, -STAND + .26), squeeze=.8, depth=.13)
    finish(film(scene), "docs/title.png")


def small(film):
    """The same words for a phone."""
    scene = stage(304)
    floor()
    lettering("All Potential Puzzles", .27, (-1.46, 0, .02), squeeze=.9, depth=.13)
    lettering("Puzzle Workshop", .61, (-1.46, 0, -STAND + .12), squeeze=.8, depth=.13)
    finish(film(scene), "docs/title-small.png")


def toys(film):
    """Puzzles from the Workshop among the shapes of a school box."""
    scene = stage(540)
    floor()
    paints, low = Paints(), -STAND
    blocks, relay = puzzles("blocks", "relay")
    # A teal arch at the back, with a yellow ball in front of it.
    wall = [(-.62, 0), (-.62, .8)] + arc(.62, math.pi, 0, at=(0, .8))[1:-1] + [(.62, .8), (.62, 0), (.34, 0), (.34, .8)] \
        + arc(.34, 0, math.pi, at=(0, .8))[1:-1] + [(-.34, .8), (-.34, 0)]
    extrude(wall, .34, paints["teal"], (.03, .75, low), (math.pi/2, 0, .3))
    made("uv_sphere", paints["yellow"], (.48, -.1, low + .25), radius=.25, segments=64, ring_count=32)
    made("cone", paints["red"], (-.92, .1, low + .42), radius1=.33, radius2=0, depth=.84, vertices=96)
    place(build(blocks), (20, 0, -28), 1.5, 1.2, (1.58, low + .52))
    place(build(relay), (66, -12, -20), 1.3, .95, (-1.77, low + .85))
    finish(film(scene), "docs/toys.png")


# Symbols on buttons -------------------------------------------------------------
def box(x, y, z, paint, at=(0, 0, 0)):
    return extrude([(-x/2, -y/2), (x/2, -y/2), (x/2, y/2), (-x/2, y/2)], z, paint, at, (0, 0, 0))


def arrow(paint, turn=0, at=(0, 0, 0)):
    return extrude([(-1, -.25), (.02, -.25), (.02, -.8), (1, 0), (.02, .8), (.02, .25), (-1, .25)], .42, paint, at, (0, 0, turn))


def chain(paints):
    parts = []
    for side, paint in ((-1, "blue"), (1, "yellow")):
        points, faces, n, k = [], [], 64, 16
        tilt = side*math.pi/4
        for i in range(n):
            a = 2*math.pi*i/n
            far = .42 if math.cos(a) >= 0 else -.42
            for j in range(k):
                b = 2*math.pi*j/k
                r = .5 + .17*math.cos(b)
                y, z = r*math.sin(a), .17*math.sin(b)
                points.append((side*.62 + far + r*math.cos(a), y*math.cos(tilt) - z*math.sin(tilt), z*math.cos(tilt) + y*math.sin(tilt)))
                u, v, m = i*k, (i+1) % n*k, (j+1) % k
                faces.append((u+j, v+j, v+m, u+m))
        parts.append(solid(points, faces, paints[paint], smooth=True))
    return parts


def signs(film):
    """Small matte models in rows of five. docs/workshop.css names their places."""
    flat, block = (-18, 0, 12), (38, 0, -28)
    plus = [(-1, -.27), (-.27, -.27), (-.27, -1), (.27, -1), (.27, -.27), (1, -.27), (1, .27), (.27, .27), (.27, 1), (-.27, 1), (-.27, .27), (-1, .27)]
    turnback = arc(1, .24*math.pi, 1.87*math.pi) + [(1.36, -.38), (.74, .4), (.12, -.38)] + arc(.5, 1.7*math.pi, .24*math.pi)

    def brand(p):
        return [box(.9, .9, .9, p[("red", "yellow", "blue", "teal")[(x + 2*y + 3*z) % 4]], (x*.92, y*.92, z*.92))
                for x in (0, 1) for y in (0, 1) for z in (0, 1)]

    def grid(p):
        return [box(2, 2, .24, p["tray"])] + [box(.78, .78, .24, p[c], (x, y, .2)) for c, x, y in
                (("red", -.45, .45), ("yellow", .45, .45), ("sky", -.45, -.45), ("green", .45, -.45))]

    def die(p):
        parts, spots = [box(1.8, 1.8, 1.8, p["red"])], [(x, y) for x in (-.45, .45) for y in (-.45, .45)]
        for turn, face in (((0, 0, 0), spots + [(0, 0)]), ((math.pi/2, 0, 0), spots[1:3] + [(0, 0)]), ((0, math.pi/2, 0), [(0, 0)])):
            frame = Euler(turn).to_matrix()
            for x, y in face:
                parts.append(extrude(arc(.19, 0, 2*math.pi, 24)[:-1], .05, p["white"], frame @ Vector((x, y, .9)), turn))
        return parts

    def save(p):
        tray = [(-1, -.5), (-.68, -.5), (-.68, -.86), (.68, -.86), (.68, -.5), (1, -.5), (1, -1.2), (-1, -1.2)]
        return [extrude([(-.27, 1.2), (.27, 1.2), (.27, .42), (.78, .42), (0, -.5), (-.78, .42), (-.27, .42)], .42, p["green"], turn=(0, 0, 0)),
                extrude(tray, .5, p["blue"], turn=(0, 0, 0))]

    def book(p):
        pages = [(0, 0), (.3, .2), (.7, .26), (1.15, .16), (1.15, .02), (.7, .1), (.3, .04), (0, -.14)]
        cover = [(0, -.14), (.3, .04), (.7, .1), (1.22, .0), (1.22, -.12), (.7, -.02), (.3, -.1), (0, -.28)]
        both = []
        for side in (-1, 1):
            both.append(extrude([(side*x, y) for x, y in pages], 1.5, p["white"]))
            both.append(extrude([(side*x, y) for x, y in cover], 1.66, p["red"]))
        both.append(box(.16, 1.1, .05, p["yellow"], (.62, -.05, .26)))
        return both

    def knobs(p):
        parts = [box(2.1, 1.7, .22, p["white"])]
        for y, x, c in ((.52, .4, "red"), (0, -.42, "yellow"), (-.52, .1, "blue")):
            parts.append(box(1.7, .1, .06, p["tray"], (0, y, .13)))
            parts.append(box(.3, .42, .36, p[c], (x, y, .28)))
        return parts

    def printer(p):
        return [box(2, 1.2, .8, p["sky"]), box(1.5, .1, 1.1, p["white"], (0, .42, .7)), box(1.44, .9, .06, p["white"], (0, -.8, -.12)),
                box(1.7, .1, .16, p["tray"], (0, -.58, -.06)), box(.24, .24, .08, p["red"], (.7, -.3, .42))]

    def folder(p):
        back = [(-1, -.75), (1, -.75), (1, .62), (-.05, .62), (-.25, .86), (-1, .86)]
        return [extrude(back, .12, p["orange"], (0, .2, 0)), box(1.6, .05, 1.2, p["white"], (.05, .1, .12)),
                extrude([(-1, -.75), (1, -.75), (1, .42), (-1, .42)], .12, p["yellow"], (0, -.06, 0), (math.pi/2 + .3, 0, 0))]

    def disk(p):
        return [extrude([(-1, -1), (1, -1), (1, .76), (.76, 1), (-1, 1)], .24, p["blue"], turn=(0, 0, 0)),
                box(1.1, .72, .1, p["white"], (-.05, .62, .12)), box(.26, .46, .06, p["tray"], (.2, .62, .18)),
                box(1.4, .86, .08, p["white"], (0, -.5, .12)), box(1, .1, .04, p["red"], (0, -.34, .17)), box(1, .1, .04, p["red"], (0, -.62, .17))]

    rows = [
        (block, brand), ((0, 0, 0), chain), (flat, lambda p: [arrow(p["blue"], math.pi/4)]),
        (flat, lambda p: [box(2, .56, .44, p["blue"])]), (flat, lambda p: [extrude(plus, .42, p["blue"], turn=(0, 0, 0))]),
        ((62, 0, -14), grid), (block, lambda p: [box(1.7, 1.7, 1.7, p["sky"])]), (flat, lambda p: [arrow(p["blue"], math.pi)]),
        (flat, lambda p: [arrow(p["blue"])]), (flat, lambda p: [extrude(turnback, .42, p["orange"], turn=(0, 0, 0))]),
        (block, die), (flat, save), (flat, lambda p: [extrude([(-.8, -1), (1.05, 0), (-.8, 1)], .46, p["green"], turn=(0, 0, 0))]),
        (flat, lambda p: [box(.62, 2, .44, p["red"], (x, 0, 0)) for x in (-.55, .55)]), ((34, 0, -16), book),
        ((52, 0, -18), knobs), ((28, 0, -24), printer), ((8, 0, -18), folder), (flat, disk), ((90, 0, 0), None),
    ]
    cell, k = 64, 4
    sheet = np.zeros((cell*math.ceil(len(rows)/5), cell*5, 4))
    for i, (angles, make) in enumerate(rows):
        if not make:
            continue
        scene = studio(cell*k, cell*k, 2.5, samples=32)
        parts = make(Paints())
        # Blueprint shapes lie in the XY plane. Stand those with a face toward the camera.
        if angles is flat or make is chain:
            angles = (90 + angles[0], angles[1], angles[2])
            angles = (min(angles[0], 74) if make is not chain else 62, 0, angles[2] - 24 if make is not chain else 0)
        place(parts, angles, 2.3, 2.3)
        y, x = i//5*cell, i % 5*cell
        sheet[y:y+cell, x:x+cell] = shrink(film(scene, f"sign-{i}"), k)
    alpha = sheet[..., 3]
    save_soft(ROOT/"docs/signs.png", sheet[..., :3]/np.maximum(alpha, .004)[..., None]*255, alpha)


JOBS = {job.__name__: job for job in (sky, page, title, small, toys, signs)}


def main(arguments):
    keep = arguments[arguments.index("--keep")+1] if "--keep" in arguments else None
    names = [a for a in arguments if a in JOBS] or list(JOBS)
    with tempfile.TemporaryDirectory() as scratch:
        for name in names:
            def film(scene, label=name):
                path = Path(keep or scratch)/f"{label}.png"
                return read_png(path) if keep and path.exists() else shoot(scene, path)
            JOBS[name](film)
            print("Pictured", name, flush=True)


if __name__ == "__main__":
    main(sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else sys.argv[1:])

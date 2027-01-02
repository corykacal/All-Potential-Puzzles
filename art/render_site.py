"""Render the website's own pictures: the sky, the title, the toys beside it and the button symbols.

From the repository root, with Node on PATH and Blender 5.2:

    blender -b --factory-startup -noaudio --python-exit-code 1 --python art/render_site.py
    ... --python art/render_site.py -- sky title small toys signs

Every picture but the sky is transparent, so the page can move each one on its own.
One art pixel covers 2 x 2 CSS pixels, as in the readme's banner. Button symbols are
sharper and have no dither, so that the controls stay easy to read.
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
from style import grow, ramp, read_png, save_png, save_soft, shrink, stipple  # noqa: E402

SHARP = 3
DOT, STEP = 2, 40         # one dithered dot in CSS pixels, and the gap between its shades
TALL = 200               # height of the heading, in CSS pixels
HORIZON = .60            # where the floor vanishes, as a part of that height
STAND = .31*TALL/100     # the floor lies this far below the horizon where the toys stand


# The sky, drawn without Blender -----------------------------------------------
HIGH = [(0, (38, 96, 178)), (.3, (76, 138, 207)), (.62, (136, 187, 228)), (.86, (196, 223, 240)), (1, (236, 240, 236))]
NEAR = [(0, (226, 234, 236)), (.35, (232, 238, 241)), (1, (250, 249, 243))]
FAR = [(0, (214, 226, 233)), (.3, (160, 193, 219)), (1, (88, 138, 192))]


def clouds(w, h, seed=11):
    """Soft heaps of cloud. Small ones lie low and large ones ride high. It repeats sideways."""
    rng, total = np.random.default_rng(seed), np.zeros((h, w))
    y, x = np.mgrid[:h, :w]
    def noise(across, down, weight):
        nonlocal total
        grid = rng.random((down + 2, across))
        u, v = x*across/w, y*down/h
        i, j = u.astype(int), v.astype(int)
        a, b = u - i, v - j
        a, b = a*a*(3 - 2*a), b*b*(3 - 2*b)
        total = total + weight*((grid[j, i % across]*(1-a) + grid[j, (i+1) % across]*a)*(1-b)
                                + (grid[j+1, i % across]*(1-a) + grid[j+1, (i+1) % across]*a)*b)
    for across, down, weight in ((9, 1, .8), (22, 3, .9), (48, 7, .5), (105, 15, .26), (230, 34, .13), (480, 70, .06)):
        noise(across, down, weight)
    total = (total - total.mean())/total.std()
    return np.clip((total - .25)/1.5, 0, 1)**.8


def sky(film):
    w, h, fine = 1920, TALL, 4
    line = round(h*HORIZON)
    out = np.zeros((h, w, 3))
    out[:line] = ramp((np.arange(line) + .5)/line, HIGH)[:, None]
    puffs = clouds(w, line)*np.interp(np.arange(line), (0, line*.25, line*.8, line), (.5, .8, .75, .2))[:, None]
    shade = np.clip(np.roll(puffs, 5, 0) - puffs, -.3, .3)[..., None]      # lit from above
    out[:line] += (np.array((253, 252, 247)) - shade*(-60, -45, -25)*-1 - out[:line])*puffs[..., None]
    y = (np.arange((h - line)*fine) + .5)/fine
    x = (np.arange(w*fine) + .5)/fine - w/2
    # A tile is a fixed size on the floor. The columns must repeat across the picture too.
    depth, near = .31*h*4.5/y, y/y[-1]
    tiles = (np.floor(x[None]/(.62*y[:, None])) + np.floor(depth)[:, None]).astype(int) & 1
    colors = np.where(tiles[..., None] == 1, ramp(near, NEAR)[:, None], ramp(near, FAR)[:, None])
    out[line:] = colors.reshape(h - line, fine, w, fine, 3).mean((1, 3))
    out = out.reshape(h//DOT, DOT, w//DOT, DOT, 3).mean((1, 3))
    save_png(ROOT/"docs/sky.png", grow(stipple(out, STEP), DOT))


# Things on the floor ------------------------------------------------------------
def floor():
    """A floor that only shows the shadows on it."""
    bpy.ops.mesh.primitive_plane_add(size=60, location=(0, 0, -STAND))
    bpy.context.object.is_shadow_catcher = True


def stage(w, h=TALL, samples=48):
    """A set as wide as the picture whose horizon and floor match the sky."""
    return studio(w*SHARP, h*SHARP, w/100, samples=samples, lens=4.2/(w/100), shift=(HORIZON - .5)*h/w)


def finish(pixels, path):
    """Dither the colours, soften the outline and stipple the shadows."""
    front = shrink(pixels, SHARP*DOT)
    alpha = front[..., 3]
    rgb = front[..., :3]/np.maximum(alpha, .004)[..., None]*255
    shadow = rgb.max(-1) < 14
    rgb = np.where(shadow[..., None], (24, 44, 92), stipple(rgb, STEP))
    thin = stipple(np.repeat((alpha*255*.85)[..., None], 3, 2), 52)[..., 0]/255
    save_soft(ROOT/path, grow(rgb, DOT), grow(np.where(shadow, thin, alpha), DOT))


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


def title(film, text="Puzzle Workshop", size=1.2, w=640, h=TALL, path="docs/title.png"):
    scene = stage(w, h)
    floor()
    lettering(text, size, (-w/200 + .14, 0, -STAND + .29), squeeze=.8, depth=.2)
    finish(film(scene), path)


def small(film):
    """The title for a phone, on two lines."""
    w, h = 250, TALL
    scene = stage(w, h)
    floor()
    lettering("Puzzle", .8, (-w/200 + .08, .35, -STAND + .80), squeeze=.84, depth=.2)
    lettering("Workshop", .8, (-w/200 + .08, 0, -STAND + .1), squeeze=.66, depth=.2)
    finish(film(scene), "docs/title-small.png")


def toys(film):
    """Puzzles from the Workshop among the shapes of a school box."""
    w = 620
    scene = stage(w)
    floor()
    paints, low = Paints(), -STAND
    blocks, relay, die, loop = puzzles("blocks", "relay", "roll", "loop")
    # A teal arch at the back, with a yellow ball in front of it.
    wall = [(-.62, 0), (-.62, .8)] + arc(.62, math.pi, 0, at=(0, .8))[1:-1] + [(.62, .8), (.62, 0), (.34, 0), (.34, .8)] \
        + arc(.34, 0, math.pi, at=(0, .8))[1:-1] + [(-.34, .8), (-.34, 0)]
    extrude(wall, .34, paints["teal"], (-.72, .75, low), (math.pi/2, 0, .3))
    made("uv_sphere", paints["yellow"], (-.28, -.1, low + .25), radius=.25, segments=64, ring_count=32)
    made("cone", paints["red"], (-1.62, .1, low + .42), smooth=True, radius1=.33, radius2=0, depth=.84, vertices=96)
    place(build(blocks), (20, 0, -28), 1.35, 1.15, (.62, low + .68))
    place(build(relay), (66, -12, -20), 1.3, .92, (-2.46, low + .78))
    track, cube = build(die)[:2]
    bpy.data.objects.remove(track)
    place([cube], (24, 8, -32), .56, .56, (1.56, low + .30))
    place(build(loop), (62, 12, -14), 1.14, .9, (2.42, low + .82))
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


JOBS = {job.__name__: job for job in (sky, title, small, toys, signs)}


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

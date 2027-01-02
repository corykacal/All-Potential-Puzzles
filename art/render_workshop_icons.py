"""Picture every workshop puzzle from its own printable solids.

Writes docs/icons/ID.png for the website and art/puzzles/ID.png for the readme.
From the repository root, with Node on PATH and Blender 5.2:

    blender -b --factory-startup -noaudio --python-exit-code 1 --python art/render_workshop_icons.py
    ... --python art/render_workshop_icons.py -- --model relay --model loop

pip install bpy works too: python art/render_workshop_icons.py --model relay
Add --keep FOLDER to save the plain renders there and reuse them on the next run.
Add --icons to leave the readme pictures alone.
A new family needs no entry here. It gets the default pose and colours.
"""
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT/"art"))
from studio import Paints, place, repaint, shoot, solid, studio  # noqa: E402
from style import dither, grow, over, read_png, save_png, save_soft, shrink, stipple, table, window  # noqa: E402

# The website's toy colours, so that a picture always matches the 3D view.
VIEWER = (ROOT/"docs/viewer.js").read_text(encoding="utf-8")
COATS = dict(re.findall(r'"(#[0-9a-f]{6})":"(#[0-9a-f]{6})"', VIEWER[VIEWER.index("const paints={"):VIEWER.index("const lacquer=")]))
# One colour per row, where the tiles are all alike.
SETS = {"quilt": ["#33446f"] + ["#1fb8a2"]*3 + ["#ffc226"]*3 + ["#e5402f"]*3}
ANGLES = {  # tilt toward the camera, roll, spin on the table, all in degrees
    "snake": (17, 0, -27),
    "relay": (62, -14, -25), "corners": (52, 0, -24), "grips": (52, 0, 24), "gate": (50, 0, -22),
    "sliders": (52, 0, 24), "dials": (58, 0, -20), "posts": (50, 0, -22), "blocks": (26, 0, -28),
    "comb": (54, 0, 22), "toggles": (50, 0, -22), "roll": (50, 0, 24), "loop": (56, 0, -20),
    "quilt": (50, 0, 20), "blackout": (38, 0, -24), "tilt": (56, 0, 20),
}
CARD, ICON = (242, 159), 104    # art pixels inside the window, and along an icon. The page shows icons at half size


def level(z):
    """Faces whose highest corner lies at z."""
    return lambda face, points: abs(max(p.z for p in points) - z) < .001


def build(model):
    """Add the puzzle's parts to the set, with its marks painted on."""
    name, paints, parts = model["id"], Paints(), []
    for i, piece in enumerate(model["parts"]):
        coat = SETS[name][i] if name in SETS else COATS.get(piece["color"].lower(), piece["color"])
        part = solid(piece["v"], piece["f"], paints[coat], smooth=name == "relay")
        parts.append(part)
        high, mesh = max(v[2] for v in piece["v"]), part.data
        if name == "comb" and i:            # the recessed letter on the upper face
            floor = min(v[2] for v in piece["v"]) + 3.4
            repaint(part, paints["ink"], lambda f, q: all(abs(p.z - floor) < .001 for p in q))
        if name == "roll" and not i:        # the track and its walls
            repaint(part, paints["teal"], level(high))
            repaint(part, paints["ink"], lambda f, q: any(abs(p.z - high + .85) < .001 for p in q))
        if name == "roll" and i:            # pips lie inside the six faces of the die
            box = [(min(a), max(a)) for a in zip(*piece["v"])]
            repaint(part, paints["ink"], lambda f, q: all(a + .001 < x < b - .001
                                                         for x, (a, b) in zip(f.center, box)))
        if name == "tilt" and not i:        # walls above the lanes, flags below
            planes = [f.center.z for f in mesh.polygons if f.normal.z > .9999]
            repaint(part, paints["teal"], lambda f, q: f.normal.z > .9999 and abs(f.center.z - max(planes)) < .001)
            repaint(part, paints["yellow"], lambda f, q: any(abs(p.z - min(planes)) < .001 for p in q))
        if name == "loop":                  # the line, its marks and the six handles
            repaint(part, paints["teal"], lambda f, q: max(p.z for p in q) > 7.7)
            repaint(part, paints["red"], level(6.9))
            repaint(part, paints["white"], level(7.2))
            repaint(part, paints["yellow"], lambda f, q: i and max(p.z for p in q) > 12)
    return parts


def icon(pixels, size):
    """Crop to the object and shrink it to a square. The grain is fine and the outline stays smooth."""
    import numpy as np
    solid_ = pixels[..., 3] > 8
    rows, cols = np.flatnonzero(solid_.any(1)), np.flatnonzero(solid_.any(0))
    crop = pixels[rows[0]:rows[-1]+1, cols[0]:cols[-1]+1].astype(float)/255
    crop[..., :3] *= crop[..., 3:]
    h, w = crop.shape[:2]
    scale = max(h, w)/size
    # Exact area average onto the small grid, one axis at a time.
    def squeeze(a, n, inside):
        edges = np.clip((np.arange(size + 1) - (size - n/scale)/2)*scale, 0, n)
        total = np.concatenate([np.zeros((1, *a.shape[1:])), np.cumsum(a, 0)])
        low = np.floor(edges).astype(int)
        part = (edges - low)[:, None, None]
        at = total[low]*(1 - part) + total[np.minimum(low + 1, n)]*part
        return (at[1:] - at[:-1])/scale
    small = squeeze(squeeze(crop, h, None).swapaxes(0, 1), w, None).swapaxes(0, 1)
    alpha = small[..., 3]
    rgb = small[..., :3]/np.maximum(alpha, .01)[..., None]*255
    return stipple(rgb), alpha


def main(arguments):
    names = [arguments[i+1] for i, a in enumerate(arguments) if a == "--model"]
    keep = arguments[arguments.index("--keep")+1] if "--keep" in arguments else None
    models = json.loads(subprocess.check_output(["node", "art/icon_models.js", *names], cwd=ROOT))
    with tempfile.TemporaryDirectory() as scratch:
        for model in models:
            name, (w, h) = model["id"], CARD
            path = Path(keep or scratch)/f"{name}.png"
            if path.exists():
                pixels = read_png(path)
            else:
                stage = studio(w*3, h*3, 2.5, samples=64)
                place(build(model), ANGLES.get(name, (50, 0, -22)), 2.06, 1.42, (0, .01))
                pixels = shoot(stage, path)
            save_soft(ROOT/f"docs/icons/{name}.png", *icon(pixels, ICON))
            if model["first"] and "--icons" not in arguments:
                card = window(dither(over(table(w, h), shrink(pixels, 3))), model["title"], model["goal"])
                save_png(ROOT/f"art/puzzles/{name}.png", grow(card))
            print("Pictured", name, flush=True)


if __name__ == "__main__":
    main(sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else sys.argv[1:])

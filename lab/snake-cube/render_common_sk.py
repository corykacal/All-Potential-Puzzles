"""Shared picture helpers for Shape Snake and Pockets.

The plastic, lights, camera, table and window all come from art/studio.py and
art/style.py. This file only loads printable meshes, poses many copies of them
and writes the repo's three formats: a window, a readme card and a site icon.
Run with a Python that has bpy. Meshes come in millimetres, z up.
"""
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT/"art"))

import bpy  # noqa: E402
import numpy as np  # noqa: E402
from mathutils import Matrix, Vector  # noqa: E402
from render_workshop_icons import CARD, COATS, ICON, icon  # noqa: E402
from studio import Paints, place, plastic, shoot, solid, studio, turned  # noqa: E402
from style import TOYS, dither, grow, over, save_gif, save_png, shrink, table, window  # noqa: E402

PICTURES = HERE/"pictures"
SHARP = 3       # render pixels along one art pixel, as in the repo's own pictures
SCRATCH = Path(os.environ.get("RENDER_SCRATCH", tempfile.gettempdir()))


def run_node(source, *args):
    """Run a short node program from the repo root and return the JSON it prints."""
    r = subprocess.run(["node", "-e", source, *map(str, args)], cwd=ROOT, capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError(r.stderr)
    return json.loads(r.stdout)


class Set:
    """One empty studio, w by h art pixels, `width` units across. A longer lens suits a wide row of things."""
    def __init__(self, w, h, width, samples=32, threads=1, sharp=SHARP, edge=.02, lens=1.302):
        self.w, self.h, self.sharp, self.edge = w, h, sharp, edge
        self.stage = studio(w*sharp, h*sharp, width, samples=samples, threads=threads, lens=lens)
        self.paints, self.meshes = Paints(), {}

    def paint(self, name):
        """A toy name, or an engine's part colour seen through the site's paint table."""
        name = COATS.get(str(name).lower(), name)
        if name not in self.paints and name != "ink" and self.edge != .02:
            self.paints[name] = plastic(TOYS.get(name, name), self.edge)
        return self.paints[name]

    def put(self, key, mesh, paint, pose=None):
        """Add a copy of a mesh. Copies with the same key share their data."""
        if key not in self.meshes:
            part = solid(mesh["v"], mesh["f"], self.paint(paint))
            self.meshes[key] = part.data
        else:
            part = bpy.data.objects.new("Part", self.meshes[key])
            bpy.context.scene.collection.objects.link(part)
        part.material_slots[0].link = "OBJECT"
        part.material_slots[0].material = self.paint(paint)
        part.matrix_world = Matrix(pose) if pose is not None else Matrix()
        return part

    def rod(self, a, b, radius, paint="ink", n=12):
        """A straight length of cord between two points."""
        a, b = Vector(a), Vector(b)
        ring = [(np.cos(t)*radius, np.sin(t)*radius) for t in np.arange(n)*2*np.pi/n]
        size = (b - a).length
        v = [(x, y, z) for z in (0, size) for x, y in ring]
        f = [(i, (i+1) % n, n + (i+1) % n, n + i) for i in range(n)]
        part = solid(v, f, self.paint(paint), smooth=True)
        part.matrix_world = Matrix.Translation(a) @ (b - a).to_track_quat("Z", "Y").to_matrix().to_4x4()
        return part

    def film(self):
        """Render and return the picture's pixels with a clear background."""
        handle, path = tempfile.mkstemp(".png", dir=SCRATCH)
        os.close(handle)
        try:
            return shoot(self.stage, path)
        finally:
            os.remove(path)

    def flat(self, pixels=None):
        """The render on the pale table, one value per art pixel."""
        return over(table(self.w, self.h), shrink(self.film() if pixels is None else pixels, self.sharp))

    def frame(self, path, title, status=None):
        """Save a finished window."""
        save_png(path, grow(window(dither(self.flat()), title, status)))
        print("WROTE", path, flush=True)


def card_set(**more):
    return Set(*CARD, 2.5, **more)


def save_icon(pixels, name):
    save_png(PICTURES/f"icon-{name}.png", *icon(pixels, ICON))


def save_card(stage, name, title, goal):
    """card-NAME.png and icon-NAME.png from one render, as render_workshop_icons.py does."""
    pixels = stage.film()
    save_icon(pixels, name)
    save_png(PICTURES/f"card-{name}.png", grow(window(dither(stage.flat(pixels)), title, goal)))
    print("WROTE", name, "card and icon", flush=True)

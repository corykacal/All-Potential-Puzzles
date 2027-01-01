"""Blender side of render.js. Reads one JSON job from stdin, writes one PNG.

The plastic, lights, camera, pale table, dither and window all come from art/,
and part colours go through the website's own table, so a classic puzzle gets
the same picture as the rest of the workshop. The plain
render passes through one temporary file that is deleted on the way out.
"""
import json
import math
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "art"))
from render_workshop_icons import COATS  # noqa: E402
from studio import Paints, place, shoot, solid, studio  # noqa: E402
from style import TOYS, dither, grow, over, save_png, shrink, table, window  # noqa: E402


def main():
    job = json.loads(sys.stdin.buffer.read().decode("utf-8"))
    # Art pixels inside the window. Frame sizes are those of style.window().
    w = job["width"]//2 - 14
    h = job["height"]//2 - 32 - (18 if job["status"] else 0)
    fine, across = 2, 2.5
    stage = studio(w*fine, h*fine, across, samples=job["samples"], threads=3)
    paints, parts = Paints(), []

    def coat(name):
        if name.startswith("#"):
            name = COATS.get(name.lower(), name)
        elif name != "ink" and name not in TOYS:
            raise ValueError(f"Unknown coat {name}. Use ink, #rrggbb or one of {', '.join(TOYS)}")
        return paints[name]

    for piece in job["parts"]:
        names = [piece["coat"], *(m["coat"] for m in piece["marks"])]
        part = solid(piece["v"], piece["f"], *map(coat, names), smooth=True)
        part.data.set_sharp_from_angle(angle=math.radians(24))
        for slot, mark in enumerate(piece["marks"], 1):
            for face in mark["faces"]:
                part.data.polygons[face].material_index = slot
        parts.append(part)
    place(parts, (job["tilt"], job["roll"], job["yaw"]), across*.84, across*h/w*.87, (0, .01))
    with tempfile.TemporaryDirectory() as scratch:
        pixels = shoot(stage, Path(scratch)/"plain.png")
    picture = dither(over(table(w, h), shrink(pixels, fine)))
    save_png(job["out"], grow(window(picture, job["title"], job["status"] or None)))


main()

"""Model the workshop controls as 15 separate Blender miniatures.

From the repository root, use Blender's --background --factory-startup
--python art/toolbar_icons.py. The one output is the transparent sprite PNG.
"""
import sys
from math import asin, cos, pi, sin
from pathlib import Path

import bpy
from mathutils import Euler

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from render_workshop_icons import material, render_sheet


def shape(name, vertices, faces, color, bevel=0):
    mesh = bpy.data.meshes.new(name)
    mesh.from_pydata(vertices, [], faces)
    mesh.update()
    obj = bpy.data.objects.new(name, mesh)
    bpy.context.scene.collection.objects.link(obj)
    obj.data.materials.append(color)
    if bevel:
        rim = obj.modifiers.new("Polished bevel", "BEVEL")
        rim.width = bevel
        rim.segments = 5
        rim.harden_normals = True
        rim.limit_method = "ANGLE"
    return obj


def solid(loop, color, height=.38, bevel=.085, center=(0, 0, 0)):
    """Extrude a flat silhouette in Z, with its front facing the camera."""
    if sum(x*v-y*u for (x, y), (u, v) in zip(loop, loop[1:]+loop[:1])) < 0:
        loop = loop[::-1]
    n = len(loop)
    verts = [(x, y, z) for z in (-height/2, height/2) for x, y in loop]
    faces = [tuple(reversed(range(n))), tuple(range(n, n*2))]
    for i in range(n):
        j = (i+1) % n
        faces.append((i, j, j+n, i+n))
    obj = shape("Enamel", verts, faces, color, bevel)
    obj.location = center
    return obj


def block(width, depth, height, color, loc=(0, 0, 0), bevel=.085):
    x, y = width/2, depth/2
    return solid([(-x, -y), (x, -y), (x, y), (-x, y)], color, height, bevel, loc)


def cube(brand):
    if not brand:
        return [block(1.7, 1.7, 1.7, blue, bevel=.17)]
    blocks = []
    for x in (-.46, .46):
        for y in (-.46, .46):
            for z in (-.46, .46):
                tile = block(.895, .895, .895, teal, (x, y, z))
                tile.data.materials.append(blue)
                tile.data.materials.append(gold)
                for face in tile.data.polygons:
                    face.material_index = 2 if face.normal.z > .5 else int(face.normal.x > .5)
                blocks.append(tile)
    return blocks


def links():
    """Two tubular stadium loops at right angles around their shared axis."""
    objects = []
    for sign, color in ((-1, blue), (1, gold)):
        vertices, faces = [], []
        count = 48
        sides = 16
        tilt = sign*pi/4
        for i in range(count):
            right = i < count//2
            a = (i % (count//2))/(count//2-1)*pi + (-pi/2 if right else pi/2)
            for j in range(sides):
                b = j*2*pi/sides
                radius = .51 + .18*cos(b)
                x = sign*.65 + (.42 if right else -.42) + radius*cos(a)
                y = radius*sin(a)
                z = .18*sin(b)
                vertices.append((x, y*cos(tilt)-z*sin(tilt), z*cos(tilt)+y*sin(tilt)))
                u, v = i*sides, (i+1) % count*sides
                k = (j+1) % sides
                faces.append((u+j, v+j, v+k, u+k))
        obj = shape("Chain", vertices, faces, color)
        for face in obj.data.polygons:
            face.use_smooth = True
        objects.append(obj)
    return objects


def arrow(color, angle=0, center=(0, 0, 0)):
    obj = solid([(-1, -.24), (.08, -.24), (.08, -.75), (1, 0),
                 (.08, .75), (.08, .24), (-1, .24)], color, center=center)
    obj.rotation_euler.z = angle
    return obj


def grid():
    base = block(2, 2, .28, navy, bevel=.14)
    tiles = [block(.79, .79, .20, aqua, (x, y, .235), .065)
             for x in (-.45, .45) for y in (-.45, .45)]
    return [base, *tiles]


def reset():
    def arc(radius):
        start, end = .24*pi, 2*pi - asin(.4/radius)
        angles = [start + (end-start)*i/36 for i in range(37)]
        return [(radius*cos(a), radius*sin(a)) for a in angles]

    path = arc(1) + [(1.33, -.4), (.72, .34), (.11, -.4)] + arc(.52)[::-1]
    obj = solid(path, orange, bevel=.062)
    obj.rotation_euler.z = .27
    return [obj]


def dice():
    die = block(1.8, 1.8, 1.8, red, bevel=.26)
    # Opposite faces total seven. The overhead view shows five, three and one.
    corners = [(x, y) for x in (-.43, .43) for y in (-.43, .43)]
    spots = [(0, 0)]
    layouts = [corners+spots, corners[::3], corners[::3]+spots, corners,
               spots, corners+[(x, 0) for x in (-.43, .43)]]
    pips = []
    for (rx, ry), points in zip([(0, 0), (pi, 0), (pi/2, 0), (-pi/2, 0),
                                 (0, pi/2), (0, -pi/2)], layouts):
        mat = Euler((rx, ry, 0)).to_matrix()
        for x, y in points:
            ring = [(x+.16*cos(i*pi/10), y+.16*sin(i*pi/10)) for i in range(20)]
            obj = solid(ring, cream, height=.04, bevel=.017)
            obj.rotation_euler = (rx, ry, 0)
            obj.location = mat.col[2]*.903
            pips.append(obj)
    return [die, *pips]


def download():
    tray = solid([(-1, -.59), (-.74, -.59), (-.74, -.91), (.74, -.91),
                  (.74, -.59), (1, -.59), (1, -1.2), (-1, -1.2)], blue, bevel=.055)
    return [arrow(gold, -pi/2, (0, .38, 0)), tray]


def brand():
    # The sheet renderer empties Blender before calling the first builder.
    global teal, aqua, blue, navy, gold, red, orange, cream
    teal, aqua, blue, navy, gold, red, orange, cream = [
        material(hex_color, metal=.24, rough=.21)
        for hex_color in ("#00b987", "#48e6df", "#1853db", "#12336f",
                          "#ffb52d", "#eb322a", "#ec5e13", "#fff9e5")
    ]
    return cube(True)


def main():
    # The button IDs in the workshop use this row-major order.
    builders = [
        brand, links, lambda: [arrow(blue, pi/4)],
        lambda: [block(2, .52, .4, blue)],
        lambda: [solid([(-1, -.25), (-.25, -.25), (-.25, -1), (.25, -1),
                        (.25, -.25), (1, -.25), (1, .25), (.25, .25), (.25, 1),
                        (-.25, 1), (-.25, .25), (-1, .25)], blue)],
        grid, lambda: cube(False), lambda: [arrow(blue, pi)], lambda: [arrow(blue)], reset,
        dice, download, lambda: [solid([(-.81, -1), (1.04, 0), (-.81, 1)], teal)],
        lambda: [block(.65, 2, .44, red, (x, 0, 0)) for x in (-.53, .53)],
        lambda: [solid([(-.65, 1), (-.07, 1), (.85, 0), (-.07, -1),
                        (-.65, -1), (.2, 0)], blue, bevel=.065)],
    ]
    angles = [(0, -.32)]*len(builders)
    angles[0] = angles[6] = (-.78, -.91)
    angles[1] = (.72, 0)
    angles[5] = (0, -.12)
    angles[10] = (-.53, -.72)
    render_sheet(builders, path="docs/tool-icons.png", columns=5, cell=144, angles=angles)


if __name__ == "__main__":
    main()

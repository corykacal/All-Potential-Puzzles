"""Render the workshop's actual solids as a compact transparent sprite sheet.

From the repository root, with Node on PATH and Blender 5.2:
blender -b --factory-startup -noaudio -t 3 --python-exit-code 1 --python art/render_workshop_icons.py
Append -- --sheet-only to leave the existing favicon untouched.
Append -- --model NAME to render one presentation PNG (comb, toggles, posts, roll, blackout, tilt, loop).
"""
import json
import math
import subprocess
import sys
from pathlib import Path

import bmesh
import bpy
from mathutils import Matrix, Vector

ROOT = Path(__file__).resolve().parent.parent


def material(color, metal=.24, rough=.21):
    """Single glossy lacquer from a six-digit sRGB hex colour."""
    def linear(x):
        return x / 12.92 if x <= .04045 else ((x + .055) / 1.055) ** 2.4

    rgb = tuple(linear(x / 255) for x in bytes.fromhex(color.lstrip("#")))
    mat = bpy.data.materials.new(color)
    node = mat.node_tree.nodes["Principled BSDF"]
    node.inputs["Base Color"].default_value = (*rgb, 1)
    node.inputs["Metallic"].default_value = metal
    node.inputs["Roughness"].default_value = rough
    node.inputs["Coat Weight"].default_value = .29
    node.inputs["Coat Roughness"].default_value = .115
    return mat


def studio():
    def strip(location, width, height, energy, color):
        bpy.ops.object.light_add(type="AREA", location=location)
        obj = bpy.context.object
        obj.rotation_euler = (-obj.location).to_track_quat("-Z", "Y").to_euler()
        light = obj.data
        light.energy, light.color = energy, color
        light.shape, light.size, light.size_y = "RECTANGLE", width, height

    # Long strips leave a luminous rim even at toolbar scale. Distant sources
    # keep light directions similar for the left and right ends of the sheet.
    strip((-19, 28, 39), 42, 18, 26900, (1, .95, .86))
    strip((32, 9, 21), 8, 30, 11500, (.63, .86, 1))
    strip((-30, -9, 10), 4, 23, 6000, (.62, .81, 1))
    strip((3, -28, 24), 30, 7, 7300, (1, .86, .76))
    strip((3, 30, -5), 36, 10, 8400, (.56, .88, 1))


def fit(objects, center, angles):
    """Center projected geometry including bevels, preserving relative poses."""
    yaw, tilt = angles
    view = Matrix.Rotation(tilt, 4, "X") @ Matrix.Rotation(yaw, 4, "Z")
    bpy.context.view_layer.update()
    depsgraph = bpy.context.evaluated_depsgraph_get()
    lo, hi = [math.inf] * 3, [-math.inf] * 3
    for obj in objects:
        evaluated = obj.evaluated_get(depsgraph)
        transform = view @ evaluated.matrix_world
        mesh = evaluated.to_mesh()
        try:
            for vertex in mesh.vertices:
                for i, x in enumerate(transform @ vertex.co):
                    lo[i], hi[i] = min(lo[i], x), max(hi[i], x)
        finally:
            evaluated.to_mesh_clear()
    midpoint = (Vector(lo) + Vector(hi)) / 2
    extent = max(hi[0] - lo[0], hi[1] - lo[1])
    if not 0 < extent < math.inf:
        raise ValueError("Builder returned an empty icon")
    transform = (Matrix.Translation(center) @ Matrix.Scale(.89 / extent, 4)
                 @ Matrix.Translation(-midpoint) @ view)
    for obj in objects:
        obj.matrix_world = transform @ obj.matrix_world


def render_sheet(builders, path, columns=5, cell=144, angles=None, favicon=None, samples=20):
    """Each builder makes one group of unparented mesh objects, Z up."""
    if not bpy.app.background:
        raise RuntimeError("Run this script in background Blender")
    bpy.ops.wm.read_factory_settings(use_empty=True)
    scene = bpy.context.scene
    rows = math.ceil(len(builders) / columns)
    render = scene.render
    render.engine = "CYCLES"
    scene.cycles.samples = samples
    scene.cycles.max_bounces = 3
    scene.cycles.use_denoising = columns == 1
    scene.view_settings.view_transform = "Standard"
    render.film_transparent = True
    render.image_settings.file_format = "PNG"
    render.image_settings.color_mode = "RGBA"
    render.resolution_percentage = 100
    render.resolution_x, render.resolution_y = columns * cell, rows * cell
    scene.world = bpy.data.worlds.new("Studio")
    scene.world.node_tree.nodes["Background"].inputs["Color"].default_value = (.32, .38, .50, 1)
    studio()
    bpy.ops.object.camera_add(location=(0, 0, 10))
    camera = scene.camera = bpy.context.object
    camera.data.type = "ORTHO"
    camera.data.ortho_scale = max(rows, columns)
    positions = []
    for index, build in enumerate(builders):
        row, col = divmod(index, columns)
        center = (col - (columns - 1) / 2, (rows - 1) / 2 - row, 0)
        positions.append(center)
        if build is None:
            continue
        fit(list(build()), center, angles[index] if angles else (-.40, -.72))

    render.filepath = str(ROOT / path)
    bpy.ops.render.render(write_still=True)
    if favicon:
        index, filename = favicon
        camera.location = (*positions[index][:2], 10)
        camera.data.ortho_scale = 1
        render.resolution_x = render.resolution_y = cell
        render.filepath = str(ROOT / filename)
        bpy.ops.render.render(write_still=True)


# The order is also the CSS sprite index. Retain the assembled proportions,
# changing only the camera, colours, and bevels for these tiny illustrations.
ANGLES = [
    ("corners", (-.35, -.70)), ("grips", (.36, -.72)), ("gate", (-.31, -.67)),
    ("sliders", (.32, -.65)), ("dials", (-.54, -.98)), ("posts", (-.27, -.78)),
    (None, None), (None, None), ("blocks", (-.47, -.97)), ("relay", (-.76, -.76)),
]
SINGLES = {
    "comb": (.36, -.69), "toggles": (-.34, -.65),
    "posts": (-.31, -.71), "roll": (.46, -.79),
    "blackout": (-.26, -.82), "tilt": (.29, -.60),
    "loop": (-.29, -.57), "quilt": (.30, -.66),
}
PAINT = {
    "#eeaa3d": "#ffbd04", "#528fb5": "#1145e4", "#2a9b8c": "#00d6b6",
    "#dd7152": "#ed2411", "#8678b7": "#9924ef", "#82b268": "#8fdf11",
    "#3b6c91": "#0089fe", "#cf758c": "#fc1754", "#394e61": "#18285b",
    "#3b779a": "#1475ff", "#71849b": "#8623da",
}


def lacquer(color):
    """Shade closely spaced edges without changing their profiles."""
    mat = material(color, .28, .24)
    bevel = mat.node_tree.nodes.new("ShaderNodeBevel")
    bevel.inputs["Radius"].default_value = .0014
    bevel.samples = 6
    normal = mat.node_tree.nodes["Principled BSDF"].inputs["Normal"]
    mat.node_tree.links.new(bevel.outputs["Normal"], normal)
    return mat


def paint_roll(mesh, die):
    if not die:
        # The bridges and landing pads share the highest plane on the track.
        top = max(v.co.z for v in mesh.vertices)
        mesh.materials.append(lacquer("#00c9cb"))
        mesh.materials.append(material("#101436", .04, .42))
        for face in mesh.polygons:
            if any(abs(mesh.vertices[k].co.z - (top - .85)) < .001 for k in face.vertices):
                face.material_index = 2
            elif any(mesh.vertices[k].co.z == top for k in face.vertices):
                face.material_index = 1
        return
    # Only the pip wells and their sloping walls lie inside the six planes
    # of the die. Keep the numbering from the generated start orientation.
    bounds = [(min(a), max(a)) for a in zip(*(v.co for v in mesh.vertices))]
    mesh.materials.append(material("#101436", .04, .42))
    for face in mesh.polygons:
        if all(lo + .001 < x < hi - .001 for x, (lo, hi) in zip(face.center, bounds)):
            face.material_index = 1


def paint_tilt(mesh):
    # Separate the raised maze walls and recessed circles and flags from the lanes.
    # Read the two extreme upward planes directly from the printed tray.
    planes = [face.center.z for face in mesh.polygons if face.normal.z > .9999]
    recess, rim = min(planes), max(planes)
    mesh.materials.append(lacquer("#00c9cb"))
    mesh.materials.append(material("#ffca3b", .13, .34))
    for face in mesh.polygons:
        if face.normal.z > .9999 and abs(face.center.z - rim) < .001:
            face.material_index = 1
        elif any(abs(mesh.vertices[k].co.z - recess) < .001 for k in face.vertices):
            face.material_index = 2


def paint_loop(mesh, knob):
    # The joined rails share a single height across the six loose disks.
    # Pick the sides by their upper edge, including the bridge ramps.
    mesh.materials.append(lacquer("#00e4d7"))
    mesh.materials.append(lacquer("#ffbd04"))
    mesh.materials.append(lacquer("#fff8dc"))
    mesh.materials.append(lacquer("#ff4320"))
    for face in mesh.polygons:
        z = max(mesh.vertices[k].co.z for k in face.vertices)
        if knob and z > 12:
            face.material_index = 2
        elif z > 7.7:
            face.material_index = 1
        elif abs(z - 6.9) < .001:
            face.material_index = 3
        elif abs(z - 7.2) < .001:
            face.material_index = 4


def miniature(model):
    family = model["id"]
    if family == "comb":
        # Lift the back right tile along its two posts to show the insertion.
        lifted = max(range(1, len(model["parts"])), key=lambda i: max(
            x + y for x, y, _ in model["parts"][i]["v"]))
    for i, part in enumerate(model["parts"]):
        mesh = bpy.data.meshes.new(family)
        mesh.from_pydata(part["v"], [], part["f"])
        mesh.update()
        obj = bpy.data.objects.new(family, mesh)
        bpy.context.scene.collection.objects.link(obj)
        paint = PAINT.get(part["color"].lower(), part["color"])
        if family in ("comb", "posts", "roll", "blackout", "tilt", "loop", "quilt"):
            if family == "quilt" and i:
                paint = ("#00d6b6", "#ffbd04", "#ed3511")[(i - 1) // 3]
            if family == "loop":
                paint = "#19418d" if i else "#18285b"
            if family == "blackout":
                # Bright top layer against a deep blue backing makes the
                # individual cutouts readable at the toolbar's small scale.
                paint = ("#18285b", "#00d6b6", "#1145e4", "#ffbd04", "#ed2411")[i]
            if family == "comb" and i == lifted:
                obj.location.z += 41
            mesh.materials.append(lacquer(paint))
            if family == "tilt" and i == 0:
                paint_tilt(mesh)
            if family == "roll":
                paint_roll(mesh, die=i == 1)
            if family == "loop":
                paint_loop(mesh, knob=i != 0)
            if family == "comb" and i:
                # Paint the actual recessed letter on the upward face.
                ink = "#121b46" if i in (1, 3, 6, 9) else "#fff9e7"
                mesh.materials.append(material(ink, .05, .36))
                for face in mesh.polygons:
                    if all(abs(mesh.vertices[k].co.z - 6.4) < .001 for k in face.vertices):
                        face.material_index = 1
            yield obj
            continue
        if family == "dials" and i >= 3:
            paint = "#f3260c" if i == 5 else "#ffb812"
        if family == "sliders" and i == 3:
            paint = "#00ddc2"
        if family == "relay":
            mesh.materials.append(material(paint, .55, .16))
            for polygon in mesh.polygons:
                polygon.use_smooth = abs(polygon.normal.z) < .9999
            yield obj
            continue

        mesh.materials.append(material(paint))
        if family == "toggles" and i:
            # The peg grips already have their own chamfers. A second bevel
            # across those small top faces can collapse them.
            yield obj
            continue
        # Merge coplanar facets before cutting the highlight into hard edges.
        bm = bmesh.new()
        bm.from_mesh(mesh)
        bmesh.ops.dissolve_limit(bm, angle_limit=.0005, verts=list(bm.verts),
                                 edges=list(bm.edges), delimit={"MATERIAL"})
        bm.to_mesh(mesh)
        bm.free()
        bevel = obj.modifiers.new("Edge highlight", "BEVEL")
        bevel.width = .36 if family in ("dials", "toggles") else .95
        bevel.segments = 3
        bevel.harden_normals = True
        obj.modifiers.new("Flat faces", "WEIGHTED_NORMAL")
        yield obj


def main():
    if "--model" in sys.argv:
        name = sys.argv[sys.argv.index("--model") + 1]
        if name not in SINGLES:
            raise ValueError("Choose one of: " + ", ".join(SINGLES))
        model, = json.loads(subprocess.check_output(["node", "art/icon_models.js", name], cwd=ROOT))
        render_sheet([lambda: miniature(model)], path=f"docs/{name}.png", columns=1,
                     cell=560, angles=[SINGLES[name]], samples=72)
        return
    models = json.loads(subprocess.check_output(["node", "art/icon_models.js"], cwd=ROOT))
    names, angles = zip(*ANGLES)
    if tuple(model["id"] for model in models) != names:
        raise ValueError("Update icon cameras and sprite positions for this model list")
    favicon = None if "--sheet-only" in sys.argv else (names.index("blocks"), "docs/favicon.png")
    builders = [(lambda model=m: miniature(model)) if m["id"] else None for m in models]
    render_sheet(builders, path="docs/puzzle-icons.png", angles=angles, samples=52, favicon=favicon)


if __name__ == "__main__":
    main()

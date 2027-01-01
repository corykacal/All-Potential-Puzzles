"""Render the workshop's actual solids as a compact transparent sprite sheet.

From the repository root, with Node on PATH and Blender 5.2:
blender -b --factory-startup -noaudio -t 3 --python-exit-code 1 --python art/render_workshop_icons.py
"""
import json
import math
import subprocess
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
    scene.cycles.use_denoising = False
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
ANGLES = {
    "corners": (-.35, -.70), "freight": (.36, -.72), "gate": (-.31, -.67),
    "sliders": (.32, -.65), "dials": (-.54, -.98), "harbor": (-.27, -.78),
    "switches": (.34, -.66), "canopy": (-.33, -.70), "blocks": (-.47, -.97),
    "relay": (-.76, -.76),
}
PAINT = {
    "#eeaa3d": "#ffbd04", "#528fb5": "#1145e4", "#2a9b8c": "#00d6b6",
    "#dd7152": "#ed2411", "#8678b7": "#9924ef", "#82b268": "#8fdf11",
    "#3b6c91": "#0089fe", "#cf758c": "#fc1754", "#394e61": "#18285b",
    "#3b779a": "#1475ff", "#71849b": "#8623da",
}


def miniature(model):
    family = model["id"]
    for i, part in enumerate(model["parts"]):
        mesh = bpy.data.meshes.new(family)
        mesh.from_pydata(part["v"], [], part["f"])
        mesh.update()
        obj = bpy.data.objects.new(family, mesh)
        bpy.context.scene.collection.objects.link(obj)
        paint = PAINT[part["color"].lower()]
        if family == "canopy" and i == len(model["parts"]) - 1:
            paint = "#1641c9"
        elif family == "canopy" and i:
            paint = "#ffba00" if paint == "#1145e4" else "#00ffc8"
        if family == "dials" and i >= 3:
            paint = "#f3260c" if i == 5 else "#ffb812"
        if family == "harbor" and paint == "#ed2411":
            paint = "#ffba00"
        if family == "sliders" and i == 3:
            paint = "#00ddc2"
        if family == "relay":
            mesh.materials.append(material(paint, .55, .16))
            for polygon in mesh.polygons:
                polygon.use_smooth = abs(polygon.normal.z) < .9999
            yield obj
            continue

        mesh.materials.append(material(paint))
        if family == "harbor" and 1 <= i <= 12:
            # The broad sail-red and ivory stripes distinguish the lighthouses
            # from the unadorned pegs under the canopy.
            for color in ("#fff5c7", "#ef1b08", "#ffbd00"):
                mesh.materials.append(material(color))
            base = min(v.co.z for v in mesh.vertices)
            for face in mesh.polygons:
                z = face.center.z - base
                if z > 3.7:
                    face.material_index = 3 if 18 < z < 21 else 2 if z > 21 or 10 < z < 14 else 1
        if family == "switches" and 1 <= i <= 12:
            mesh.materials.append(material("#ff5b02" if i % 2 else "#ffd619"))
            base = min(v.co.z for v in mesh.vertices)
            for face in mesh.polygons:
                if face.center.z > base + 3.7:
                    face.material_index = 1

        # Merge coplanar facets before cutting the highlight into hard edges.
        bm = bmesh.new()
        bm.from_mesh(mesh)
        bmesh.ops.dissolve_limit(bm, angle_limit=.0005, verts=list(bm.verts),
                                 edges=list(bm.edges), delimit={"MATERIAL"})
        bm.to_mesh(mesh)
        bm.free()
        bevel = obj.modifiers.new("Edge highlight", "BEVEL")
        bevel.width = .36 if family in ("dials", "harbor", "switches") else .95
        bevel.segments = 3
        bevel.harden_normals = True
        obj.modifiers.new("Flat faces", "WEIGHTED_NORMAL")
        yield obj


def main():
    models = json.loads(subprocess.check_output(["node", "art/icon_models.js"], cwd=ROOT))
    if [model["id"] for model in models] != list(ANGLES):
        raise ValueError("Update icon cameras and sprite positions for this model list")
    render_sheet([lambda model=m: miniature(model) for m in models],
                 path="docs/puzzle-icons.png", angles=list(ANGLES.values()), samples=52,
                 favicon=(list(ANGLES).index("blocks"), "docs/favicon.png"))


if __name__ == "__main__":
    main()

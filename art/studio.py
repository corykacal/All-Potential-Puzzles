"""The house look in Blender. Matte toy bricks in primary colours under soft lights.

Renders have a transparent background. style.py adds the sky, the floor, the
window and the dither, so one render can serve a card and an icon alike.
Works in Blender 5.2 or with the bpy package from PyPI.
"""
import math
from pathlib import Path

import bpy
import numpy as np
from mathutils import Matrix, Vector

from style import TOYS, read_png

def linear(color):
    def f(x):
        return x/12.92 if x <= .04045 else ((x + .055)/1.055)**2.4
    return (*(f(v/255) for v in bytes.fromhex(color.lstrip("#"))), 1)


def studio(w, h, width, samples=24, threads=0, lens=1.302, shift=0):
    """An empty set. The picture is `width` units across at the origin.

    The camera is level and looks along +Y, with X to the right and Z up.
    """
    bpy.ops.wm.read_factory_settings(use_empty=True)
    scene = bpy.context.scene
    render, cycles = scene.render, scene.cycles
    render.engine = "CYCLES"
    cycles.samples, cycles.use_denoising = samples, True
    cycles.max_bounces, cycles.glossy_bounces = 5, 4
    cycles.sample_clamp_indirect = 6
    scene.view_settings.view_transform = "Standard"
    render.film_transparent = True
    render.image_settings.file_format = "PNG"
    render.image_settings.color_mode = "RGBA"
    render.resolution_x, render.resolution_y, render.resolution_percentage = w, h, 100
    render.use_persistent_data = True
    if threads:
        render.threads_mode, render.threads = "FIXED", threads
    surroundings(scene)
    data = bpy.data.cameras.new("Camera")
    camera = scene.camera = bpy.data.objects.new("Camera", data)
    scene.collection.objects.link(camera)
    camera.location = (0, -lens*width, 0)
    camera.rotation_euler = (math.pi/2, 0, 0)
    data.sensor_fit, data.sensor_width = "HORIZONTAL", 36
    data.lens, data.shift_y, data.clip_end = 36*lens, shift, 400
    return scene


def surroundings(scene):
    """An even pale room with one large soft key light, a fill and a little light from behind."""
    world = scene.world = bpy.data.worlds.new("Room")
    light = world.node_tree.nodes["Background"]
    light.inputs["Color"].default_value = linear("#e6eef8")
    light.inputs["Strength"].default_value = .62

    def lamp(at, size, power, color):
        data = bpy.data.lights.new("Lamp", "AREA")
        data.shape, data.size, data.energy, data.color = "DISK", size, power, color
        thing = bpy.data.objects.new("Lamp", data)
        scene.collection.objects.link(thing)
        thing.location = at
        thing.rotation_euler = (-thing.location).to_track_quat("-Z", "Y").to_euler()
    lamp((-3.4, -4.4, 5.6), 2.6, 330, (1, .97, .92))
    lamp((4.8, -3.6, 2.2), 4, 90, (.86, .93, 1))
    lamp((1.5, 4.5, 4), 3, 110, (.9, .96, 1))


def plastic(color, edge=.02):
    """Matte moulded plastic with softly rounded edges. Only the edges catch the light."""
    mat = bpy.data.materials.new(color)
    tree = mat.node_tree
    node, bevel = tree.nodes["Principled BSDF"], tree.nodes.new("ShaderNodeBevel")
    for key, value in (("Base Color", linear(color)), ("Roughness", .5), ("Specular IOR Level", .3)):
        node.inputs[key].default_value = value
    bevel.samples, bevel.inputs["Radius"].default_value = 6, edge
    tree.links.new(bevel.outputs["Normal"], node.inputs["Normal"])
    return mat


def ink(color="#182446"):
    """Flat dark paint for letters, pips and slots."""
    mat = bpy.data.materials.new("Ink")
    node = mat.node_tree.nodes["Principled BSDF"]
    node.inputs["Base Color"].default_value = linear(color)
    node.inputs["Roughness"].default_value = .6
    node.inputs["Specular IOR Level"].default_value = 0
    return mat


class Paints(dict):
    """Each material once per scene, made when first asked for by toy name or by colour."""
    def __missing__(self, name):
        self[name] = ink() if name == "ink" else plastic(TOYS.get(name, name))
        return self[name]


def solid(vertices, faces, *materials, smooth=False):
    mesh = bpy.data.meshes.new("Part")
    mesh.from_pydata(vertices, [], faces)
    mesh.update()
    part = bpy.data.objects.new("Part", mesh)
    bpy.context.scene.collection.objects.link(part)
    for mat in materials:
        mesh.materials.append(mat)
    if smooth:
        mesh.polygons.foreach_set("use_smooth", [True]*len(mesh.polygons))
    return part


def repaint(part, mat, chosen):
    """Give a material to the faces that chosen(face, its vertex coordinates) picks."""
    mesh = part.data
    mesh.materials.append(mat)
    for face in mesh.polygons:
        if chosen(face, [mesh.vertices[k].co for k in face.vertices]):
            face.material_index = len(mesh.materials) - 1


def turned(tilt, roll, spin):
    """Spin on the table, tip toward the camera, then roll in the picture."""
    tilt, roll, spin = map(math.radians, (tilt, roll, spin))
    return Matrix.Rotation(roll, 4, "Y") @ Matrix.Rotation(tilt, 4, "X") @ Matrix.Rotation(spin, 4, "Z")


def corners(parts):
    bpy.context.view_layer.update()
    return np.concatenate([np.array([part.matrix_world @ v.co for v in part.data.vertices]) for part in parts])


def place(parts, angles, width, height, at=(0, 0)):
    """Turn a group, then scale it until the camera sees it fill the box centred at (x, z)."""
    points, turn = corners(parts), turned(*angles)
    middle = (points.min(0) + points.max(0))/2
    seen = (points - middle) @ np.array(turn.to_3x3()).T
    far = -bpy.context.scene.camera.location.y
    scale, x, z = width/np.ptp(seen[:, 0]), *at
    for _ in range(12):
        near = far/(far + seen[:, 1]*scale)
        across, up = (seen[:, 0]*scale + x)*near, (seen[:, 2]*scale + z)*near
        x += at[0] - (across.min() + across.max())/2
        z += at[1] - (up.min() + up.max())/2
        scale *= min(width/np.ptp(across), height/np.ptp(up))
    move = (Matrix.Translation((x, 0, z)) @ Matrix.Scale(scale, 4) @ turn @ Matrix.Translation(-Vector(middle)))
    for part in parts:
        part.matrix_world = move @ part.matrix_world
    return move


def typeface():
    """A bold book serif. Liberation Serif has the widths of Times New Roman."""
    for path in ("/usr/share/fonts/truetype/liberation/LiberationSerif-Bold.ttf",
                 "/usr/share/fonts/liberation-serif/LiberationSerif-Bold.ttf",
                 "/Library/Fonts/Times New Roman Bold.ttf",
                 "/System/Library/Fonts/Supplemental/Times New Roman Bold.ttf",
                 "C:/Windows/Fonts/timesbd.ttf"):
        if Path(path).exists():
            return bpy.data.fonts.load(path)
    raise FileNotFoundError("Install Liberation Serif Bold, or add your serif to typeface()")


def lettering(text, size, at, squeeze=.74, depth=.16, mat=None):
    """Gold letters standing upright, facing the camera, with the left end of the baseline at `at`."""
    curve = bpy.data.curves.new("Words", "FONT")
    curve.font, curve.body, curve.size = typeface(), text, size
    curve.extrude, curve.offset = depth*size/2, -.01*size
    curve.bevel_depth, curve.bevel_resolution = .026*size, 2
    curve.space_character, curve.space_word = 1.05, .9
    words = bpy.data.objects.new("Words", curve)
    bpy.context.scene.collection.objects.link(words)
    words.matrix_world = Matrix.Translation(at) @ Matrix.Rotation(math.pi/2, 4, "X") @ Matrix.Diagonal((squeeze, 1, 1, 1))
    curve.materials.append(mat or brass(size))
    return words


def brass(size):
    """Peach at the top of a letter, gold at its waist and orange at its foot."""
    mat = bpy.data.materials.new("Brass")
    tree = mat.node_tree
    make, link = tree.nodes.new, tree.links.new
    node = tree.nodes["Principled BSDF"]
    spot, axis = make("ShaderNodeTexCoord"), make("ShaderNodeSeparateXYZ")
    level, colors = make("ShaderNodeMapRange"), make("ShaderNodeValToRGB")
    level.inputs["From Min"].default_value, level.inputs["From Max"].default_value = -.02*size, .7*size
    link(spot.outputs["Object"], axis.inputs[0])
    link(axis.outputs["Y"], level.inputs["Value"])
    link(level.outputs["Result"], colors.inputs["Fac"])
    ramp = colors.color_ramp.elements
    ramp[0].position, ramp[0].color = 0, linear("#dc6c00")
    ramp[1].position, ramp[1].color = 1, linear("#ffc088")
    ramp.new(.35).color = linear("#ee9016")
    ramp.new(.7).color = linear("#f7a42c")
    # The sides of the letters are brown, so that each stroke keeps a dark edge.
    facing, side = make("ShaderNodeSeparateXYZ"), make("ShaderNodeMix")
    side.data_type, side.clamp_factor = "RGBA", True
    link(spot.outputs["Normal"], facing.inputs[0])
    edge = make("ShaderNodeMapRange")
    edge.inputs["From Min"].default_value, edge.inputs["From Max"].default_value = .15, .6
    link(facing.outputs["Z"], edge.inputs["Value"])
    link(edge.outputs["Result"], side.inputs[0])
    side.inputs[6].default_value = linear("#7c3604")
    link(colors.outputs["Color"], side.inputs[7])
    # Bevels that face up and left catch the light. The opposite ones fall into shade.
    slope, tone, shade = make("ShaderNodeVectorMath"), make("ShaderNodeMapRange"), make("ShaderNodeVectorMath")
    slope.operation, shade.operation = "DOT_PRODUCT", "SCALE"
    slope.inputs[1].default_value = (-.55, .8, 0)
    for key, value in (("From Min", -.7), ("From Max", .7), ("To Min", .5), ("To Max", 1.5)):
        tone.inputs[key].default_value = value
    link(spot.outputs["Normal"], slope.inputs[0])
    link(slope.outputs["Value"], tone.inputs["Value"])
    link(side.outputs[2], shade.inputs[0])
    link(tone.outputs["Result"], shade.inputs["Scale"])
    # Glow supplies most of the colour, so the letters stay gold against a blue sky.
    dim = make("ShaderNodeVectorMath")
    dim.operation = "SCALE"
    dim.inputs["Scale"].default_value = .3
    link(shade.outputs[0], dim.inputs[0])
    link(dim.outputs[0], node.inputs["Base Color"])
    link(shade.outputs[0], node.inputs["Emission Color"])
    for key, value in (("Emission Strength", .9), ("Metallic", 0), ("Roughness", .3),
                       ("Coat Weight", 0), ("Specular IOR Level", .5), ("Specular Tint", linear("#ffb060"))):
        node.inputs[key].default_value = value
    return mat


def shoot(scene, path):
    """Render to a PNG and hand it back as pixels."""
    scene.render.filepath = str(path)
    bpy.ops.render.render(write_still=True)
    return read_png(path)

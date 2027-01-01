"""Shared Blender studio for the Shape Snake and Keyed Cube pictures.

Run through render_snake.py / render_keyed.py with a Python that has bpy.
Meshes come in millimetres, z up. One Blender unit is UNIT millimetres.
"""
import json
import math
import os
import subprocess
import time

import bpy
import numpy as np
from mathutils import Matrix, Vector

UNIT = 20.0
OUT = os.environ.get("RENDER_OUT", "renders")
SCRATCH = os.path.join(OUT, "scratch")

# sRGB lacquers, matched by eye to docs/puzzle-icons.png.
LACQUER = {
    "blue": "#0826C4", "navy": "#1C2C5E", "aqua": "#14CFC0", "yellow": "#FFC000",
    "orange": "#FF7A00", "red": "#E8202A", "green": "#5FCB1E", "violet": "#7A26E8",
    "pink": "#FF7A9A", "white": "#F2F2EE", "ink": "#15161C",
}


def linear(hexa):
    c = [int(hexa[i:i + 2], 16) / 255 for i in (1, 3, 5)]
    return [x / 12.92 if x <= .04045 else ((x + .055) / 1.055) ** 2.4 for x in c] + [1]


def run_node(source, *args):
    """Run a short node program and return the JSON it prints."""
    r = subprocess.run(["node", "-e", source, *map(str, args)], capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError(r.stderr)
    return json.loads(r.stdout)


# ---------------------------------------------------------------- scene

def reset(width, height, samples=14, threads=2):
    bpy.ops.wm.read_factory_settings(use_empty=True)
    s = bpy.context.scene
    s.render.engine = "CYCLES"
    s.render.resolution_x, s.render.resolution_y = width, height
    s.render.threads_mode, s.render.threads = "FIXED", threads
    s.render.film_transparent = True
    s.render.image_settings.file_format = "PNG"
    s.render.image_settings.color_mode = "RGBA"
    s.view_settings.view_transform = "Standard"
    c = s.cycles
    c.device = "CPU"
    c.samples, c.use_adaptive_sampling, c.adaptive_threshold = samples, True, .05
    c.use_denoising, c.denoiser = True, "OPENIMAGEDENOISE"
    c.max_bounces, c.diffuse_bounces, c.glossy_bounces = 3, 2, 2
    c.caustics_reflective = c.caustics_refractive = False
    return s


def lacquer(name):
    """Glossy clear-coated plastic."""
    if name in bpy.data.materials:
        return bpy.data.materials[name]
    m = bpy.data.materials.new(name)
    m.use_nodes = True
    b = m.node_tree.nodes["Principled BSDF"]
    b.inputs["Base Color"].default_value = linear(LACQUER.get(name, name))
    b.inputs["Roughness"].default_value = .36
    b.inputs["Specular IOR Level"].default_value = .25
    b.inputs["Coat Weight"].default_value = .45
    b.inputs["Coat Roughness"].default_value = .16
    return m


def mesh(name, v, f, soften=.3):
    """Mesh data from millimetre vertices and triangles. Shape is the export
    mesh; soften (mm) only breaks its sharp edges so they catch a highlight."""
    import bmesh
    b = bmesh.new()
    p = [b.verts.new(tuple(c / UNIT for c in q)) for q in v]
    for q in f:
        b.faces.new([p[i] for i in q])
    bmesh.ops.recalc_face_normals(b, faces=b.faces)
    bmesh.ops.dissolve_limit(b, angle_limit=math.radians(.5), verts=b.verts, edges=b.edges)
    if soften:
        sharp = [e for e in b.edges if len(e.link_faces) == 2 and e.calc_face_angle(0) > math.radians(30)]
        bmesh.ops.bevel(b, geom=sharp, offset=soften / UNIT, segments=2, profile=.5,
                        affect="EDGES", clamp_overlap=True)
    m = bpy.data.meshes.new(name)
    b.to_mesh(m)
    b.free()
    m.shade_smooth()
    m.set_sharp_from_angle(angle=math.radians(28))
    return m


def place(data, matrix, material, name="part"):
    """Instance mesh data. matrix is a 4x4 pose in millimetres."""
    o = bpy.data.objects.new(name, data)
    m = Matrix([list(r) for r in matrix])
    m.translation = m.translation / UNIT
    o.matrix_world = m
    bpy.context.collection.objects.link(o)
    # Large flats keep a flat highlight; only the broken edges shade round.
    w = o.modifiers.new("flats", "WEIGHTED_NORMAL")
    w.keep_sharp, w.weight = True, 100
    if material is None:  # already painted face by face
        return o
    if not o.data.materials:
        o.data.materials.append(None)
    o.material_slots[0].link = "OBJECT"
    o.material_slots[0].material = material
    return o


def rod(a, b, radius, material):
    """Round bar between two points in millimetres."""
    a, b = Vector(a) / UNIT, Vector(b) / UNIT
    bpy.ops.mesh.primitive_cylinder_add(radius=radius / UNIT, depth=(b - a).length, location=(a + b) / 2, vertices=32)
    o = bpy.context.object
    o.rotation_euler = (b - a).to_track_quat("Z", "Y").to_euler()
    for q in o.data.polygons:
        q.use_smooth = len(q.vertices) == 4
    o.data.materials.append(material)
    return o


def ball(at, radius, material):
    bpy.ops.mesh.primitive_uv_sphere_add(radius=radius / UNIT, location=Vector(at) / UNIT, segments=24, ring_count=12)
    bpy.ops.object.shade_smooth()
    bpy.context.object.data.materials.append(material)


def marker(at, half):
    """Invisible box that only tells the camera what else to keep in view."""
    o = bpy.data.objects.new("marker", mesh("marker", [[x, y, z] for x in (-half, half) for y in (-half, half) for z in (-half, half)],
                                            [[0, 1, 3, 2], [4, 6, 7, 5], [0, 4, 5, 1], [2, 3, 7, 6], [0, 2, 6, 4], [1, 5, 7, 3]], 0))
    o.hide_render = True
    o.location = Vector(at) / UNIT
    bpy.context.collection.objects.link(o)
    bpy.context.view_layer.update()
    return o


def corners(objects):
    return [o.matrix_world @ Vector(c) for o in objects for c in o.bound_box]


def area(location, target, size, power, colour=(1, 1, 1)):
    d = bpy.data.lights.new("softbox", "AREA")
    d.shape, d.size, d.energy, d.color = "DISK", size, power, colour
    o = bpy.data.objects.new("softbox", d)
    o.location = location
    o.rotation_euler = (Vector(target) - Vector(location)).to_track_quat("-Z", "Y").to_euler()
    bpy.context.collection.objects.link(o)


def studio(objects, ground=None, backdrop="white", view=-60, sun=1.0):
    """Key, fill and rim softboxes scaled to the subject, plus the ground.
    view is the camera azimuth in degrees; lights follow it."""
    pts = corners(objects)
    lo = Vector(map(min, zip(*pts)))
    hi = Vector(map(max, zip(*pts)))
    mid, r = (lo + hi) / 2, (hi - lo).length / 2
    z = lo.z if ground is None else ground / UNIT

    def at(az, el, dist):
        a, e = math.radians(view + az), math.radians(el)
        return mid + Vector((math.cos(a) * math.cos(e), math.sin(a) * math.cos(e), math.sin(e))) * r * dist

    k = r * r * sun * (1.35 if backdrop == "retro" else 1)
    area(at(-55, 58, 3.4), mid, r * 2.2, 90 * k, (1, .97, .92))
    area(at(65, 32, 3.6), mid, r * 3.0, 30 * k, (.88, .94, 1))
    area(at(170, 50, 3.4), mid, r * 1.8, 80 * k)
    w = bpy.data.worlds.new("w")
    bpy.context.scene.world = w
    w.use_nodes = True
    bg = w.node_tree.nodes["Background"]
    bg.inputs[0].default_value = (.45, .66, 1, 1) if backdrop == "retro" else (1, 1, 1, 1)
    # Dimmer from below, or undersides turn milky.
    n, l = w.node_tree.nodes, w.node_tree.links
    g, x, m = n.new("ShaderNodeNewGeometry"), n.new("ShaderNodeSeparateXYZ"), n.new("ShaderNodeMapRange")
    for i, v in enumerate((-.5, .2, .12, .55 if backdrop == "retro" else .42), 1):
        m.inputs[i].default_value = v
    l.new(g.outputs["Position"], x.inputs[0])
    l.new(x.outputs["Z"], m.inputs[0])
    l.new(m.outputs[0], bg.inputs[1])

    bpy.ops.mesh.primitive_plane_add(size=r * (120 if backdrop == "retro" else 30), location=(mid.x, mid.y, z))
    floor = bpy.context.object
    if backdrop == "retro":
        floor.data.materials.append(checker(r * .26))
    else:
        floor.is_shadow_catcher = True
        # A floor-only light without shadows keeps the cast shadow pale.
        d = bpy.data.lights.new("lift", "SUN")
        d.energy, d.use_shadow = 4, False
        o = bpy.data.objects.new("lift", d)
        bpy.context.collection.objects.link(o)
        only = bpy.data.collections.new("floor only")
        only.objects.link(floor)
        o.light_linking.receiver_collection = only
    return floor


def checker(square):
    m = bpy.data.materials.new("checker")
    m.use_nodes = True
    n, l = m.node_tree.nodes, m.node_tree.links
    g, c = n.new("ShaderNodeNewGeometry"), n.new("ShaderNodeTexChecker")
    c.inputs["Color1"].default_value = linear("#F4F4F0")
    c.inputs["Color2"].default_value = linear("#0C8C8C")
    c.inputs["Scale"].default_value = 1 / square
    add = n.new("ShaderNodeVectorMath")
    add.inputs[1].default_value = (.01, .01, .5 * square)
    flat = n.new("ShaderNodeVectorMath")
    flat.operation = "MULTIPLY"
    flat.inputs[1].default_value = (1, 1, 0)
    l.new(g.outputs["Position"], flat.inputs[0])
    l.new(flat.outputs[0], add.inputs[0])
    l.new(add.outputs[0], c.inputs["Vector"])
    b = n["Principled BSDF"]
    b.inputs["Roughness"].default_value = .16
    l.new(c.outputs["Color"], b.inputs["Base Color"])
    # Haze: the far floor fades into the foot of the sky.
    far, ramp, haze, mix = (n.new("ShaderNode" + k) for k in ("CameraData", "MapRange", "Emission", "MixShader"))
    ramp.inputs[1].default_value, ramp.inputs[2].default_value = 20 * square, 110 * square
    haze.inputs[0].default_value = linear("#D6EAFF")
    l.new(far.outputs["View Distance"], ramp.inputs[0])
    l.new(ramp.outputs[0], mix.inputs[0])
    l.new(b.outputs[0], mix.inputs[1])
    l.new(haze.outputs[0], mix.inputs[2])
    l.new(mix.outputs[0], n["Material Output"].inputs["Surface"])
    return m


def camera(objects, az, el, lens=70, margin=1.06, rise=0):
    """Look along (az, el) degrees and back off until every corner fits.
    rise slides the frame up, in frame widths, to let some sky in."""
    s = bpy.context.scene
    d = bpy.data.cameras.new("cam")
    d.lens, d.clip_end, d.shift_y = lens, 5000, rise
    o = bpy.data.objects.new("cam", d)
    bpy.context.collection.objects.link(o)
    s.camera = o
    a, e = math.radians(az), math.radians(el)
    back = Vector((math.cos(a) * math.cos(e), math.sin(a) * math.cos(e), math.sin(e)))
    q = back.to_track_quat("Z", "Y")
    o.rotation_euler = q.to_euler()
    inv = q.inverted()
    pts = [inv @ p for p in corners(objects)]
    w, h = s.render.resolution_x, s.render.resolution_y
    tx = 18 / lens * min(1, w / h) / margin
    ty = 18 / lens * min(1, h / w) / margin
    # Perspective fit: each axis is a small linear problem in centre and distance.
    def fit(k, t):
        hi = max(p[k] + p.z * t for p in pts)
        lo = min(p[k] - p.z * t for p in pts)
        return (hi + lo) / 2, (hi - lo) / 2 / t
    (cx, dx), (cy, dy) = fit(0, tx), fit(1, ty)
    dist = max(dx, dy)
    o.location = q @ Vector((cx, cy, dist))
    return o


# ---------------------------------------------------------------- output

BAYER = np.array([[0, 8, 2, 10], [12, 4, 14, 6], [3, 11, 1, 9], [15, 7, 13, 5]]) / 16 + 1 / 32


def dithered_sky(width, height, horizon, pixel=3):
    """Ordered dither between a few blues, chunky pixels, like a 256-colour desktop."""
    w, h = -(-width // pixel), -(-height // pixel)
    steps = np.array([[20, 58, 190], [46, 102, 222], [92, 150, 240], [150, 196, 250], [214, 234, 255]], float)
    t = np.linspace(0, 1, h)[:, None] * height / max(horizon, 1)
    t = np.clip(t, 0, 1) ** 1.15 * (len(steps) - 1)
    t = np.repeat(t, w, 1)
    tile = np.tile(BAYER, (h // 4 + 1, w // 4 + 1))[:h, :w]
    k = np.clip((np.floor(t) + (t % 1 > tile)).astype(int), 0, len(steps) - 1)
    return steps[k].repeat(pixel, 0).repeat(pixel, 1)[:height, :width]


def horizon_row(cam):
    s = bpy.context.scene
    d = cam.matrix_world.to_quaternion() @ Vector((0, 0, -1))
    pitch = math.asin(-d.z)
    w, h = s.render.resolution_x, s.render.resolution_y
    f = cam.data.lens / 36 * max(w, h)
    return h / 2 - math.tan(pitch) * f + cam.data.shift_y * max(w, h)


def shoot(path, backdrop="white", ground="white"):
    """Render, denoise, composite. Writes path, plus *-clear.png with alpha
    when the ground is white."""
    from PIL import Image
    s = bpy.context.scene
    os.makedirs(os.path.dirname(path), exist_ok=True)
    raw = path[:-4] + "-clear.png"
    s.render.filepath = raw
    t = time.time()
    bpy.ops.render.render(write_still=True)
    img = np.asarray(Image.open(raw).convert("RGBA")).astype(float)
    a = img[..., 3:] / 255
    if backdrop == "retro":
        back = dithered_sky(img.shape[1], img.shape[0], horizon_row(s.camera))
        Image.fromarray(np.uint8(np.clip(img[..., :3] * a + back * (1 - a), 0, 255))).save(path)
        os.remove(raw)
    else:
        Image.fromarray(np.uint8(np.clip(img[..., :3] * a + 255 * (1 - a), 0, 255))).save(path)
    print(f"RENDERED {path} {time.time() - t:.0f}s", flush=True)


def strip(paths, out, width=1400, gap=12, columns=None, labels=None):
    """Contact strip of finished pictures on white."""
    from PIL import Image, ImageDraw, ImageFont
    columns = columns or len(paths)
    w = (width - gap * (columns + 1)) // columns
    ims = [Image.open(p).convert("RGB") for p in paths]
    h = round(w * ims[0].height / ims[0].width)
    rows = -(-len(ims) // columns)
    sheet = Image.new("RGB", (width, rows * (h + gap) + gap), "white")
    pen = ImageDraw.Draw(sheet)
    for i, im in enumerate(ims):
        x, y = gap + i % columns * (w + gap), gap + i // columns * (h + gap)
        sheet.paste(im.resize((w, h), Image.LANCZOS), (x, y))
        if labels:
            pen.text((x + 4, y + 2), labels[i], "#1C2C5E", ImageFont.load_default(22))
    sheet.save(out)
    print("WROTE", out)

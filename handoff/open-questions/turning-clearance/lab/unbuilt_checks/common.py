"""Shared helpers for the checks in this folder: solids, clearance sweeps, and the repository's print check.

Needs: pip install numpy scipy manifold3d. The print check also needs node and lab/engine/print.js.
All sizes are millimetres. A part is stored the way it prints, lowest point at z = 0.
"""
import json, math, os, struct, subprocess, tempfile
import numpy as np
from manifold3d import Manifold, CrossSection

HERE = os.path.dirname(os.path.abspath(__file__))


def cyl(r, z0, z1, x=0, y=0, r1=None):
    """Upright cylinder or cone, radius r at z0 and r1 at z1."""
    return Manifold.cylinder(z1 - z0, r, r if r1 is None else r1, 96).translate((x, y, z0))


def box(x0, x1, y0, y1, z0, z1):
    return Manifold.cube((x1 - x0, y1 - y0, z1 - z0)).translate((x0, y0, z0))


def poly(points, z0, z1):
    """Prism over one outline, or a list of outlines."""
    pts = np.asarray(points, float)
    return CrossSection([pts]).extrude(z1 - z0).translate((0, 0, z0))


def ring_sector(r0, r1, a0, a1, z0, z1, step=2.0):
    """Part of a ring between two angles in degrees."""
    n = max(2, int(abs(a1 - a0) / step) + 1); t = np.radians(np.linspace(a0, a1, n))
    o = np.stack([r1 * np.cos(t), r1 * np.sin(t)], 1); i = np.stack([r0 * np.cos(t[::-1]), r0 * np.sin(t[::-1])], 1)
    return poly(np.concatenate([o, i]) if r0 > 0 else np.concatenate([o, [[0, 0]]]), z0, z1)


def turn(m, axis, deg, at=(0, 0, 0)):
    """Rotate by deg about the line through `at` along `axis`."""
    a = np.asarray(axis, float); a = a / np.linalg.norm(a); c, s = math.cos(math.radians(deg)), math.sin(math.radians(deg))
    K = np.array([[0, -a[2], a[1]], [a[2], 0, -a[0]], [-a[1], a[0], 0]]); R = np.eye(3) + s * K + (1 - c) * K @ K
    at = np.asarray(at, float); return m.transform(np.hstack([R, (at - R @ at)[:, None]]))


def overlap(a, b):
    """Shared volume in cubic mm."""
    return (a ^ b).volume()


def gap(a, b, reach=3.0):
    """Smallest distance between two solids, 0 when they touch or overlap."""
    return 0.0 if overlap(a, b) > 1e-6 else a.min_gap(b, reach)


def deepest(a, b):
    """Rough depth of an overlap: shared volume divided by half the surface of the shared piece."""
    c = a ^ b; return 0.0 if c.volume() < 1e-9 else 2 * c.volume() / c.surface_area()


def stl(m, name):
    """Write a binary STL beside this file and return its path."""
    g = m.to_mesh(); v = np.asarray(g.vert_properties)[:, :3]; f = np.asarray(g.tri_verts); path = os.path.join(HERE, name)
    with open(path, 'wb') as h:
        h.write(b'test part, millimetres'.ljust(80, b' ')); h.write(struct.pack('<I', len(f)))
        for t in f:
            p = v[t]; n = np.cross(p[1] - p[0], p[2] - p[0]); L = np.linalg.norm(n); n = n / L if L else n
            h.write(struct.pack('<12fH', *n, *p.ravel(), 0))
    return path


def engine():
    """Folder of the repository's puzzle engine."""
    for p in (os.environ.get('ENGINE', ''), os.path.join(HERE, '..', 'engine')):
        if p and os.path.exists(os.path.join(p, 'print.js')): return os.path.abspath(p)
    return None


def printable(m, grid=0.2):
    """Islands, overhangs, bridges, steep undersides and thin walls, from lab/engine/print.js. Returns its report."""
    if engine() is None: return None
    g = m.to_mesh(); v = np.asarray(g.vert_properties)[:, :3].astype(float); v = v - [0, 0, v[:, 2].min()]
    with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as h:
        json.dump({'name': 'part', 'v': v.tolist(), 'f': np.asarray(g.tri_verts).tolist()}, h)
    js = ("const P=require(process.argv[1]);const p=JSON.parse(require('fs').readFileSync(process.argv[2]));"
          "const f=P.faults||P.default||P;console.log(JSON.stringify(f(p,{grid:+process.argv[3]})))")
    r = subprocess.run(['node', '-e', js, os.path.join(engine(), 'print.js'), h.name, str(grid)], capture_output=True, text=True)
    os.unlink(h.name)
    if r.returncode: raise RuntimeError(r.stderr[-600:])
    return json.loads(r.stdout)


def report(name, m, grid=0.2):
    r = printable(m, grid); pieces = len(m.decompose())
    if r is None: print(f"  {name}: {pieces} shell(s), print check skipped (lab/engine/print.js not found)"); return None
    by = {}
    for f in r['faults']: by.setdefault(f['kind'], []).append(f)
    txt = '; '.join(f"{k} x{len(v)}, worst {max(v, key=lambda q: q['size'])['size'] if k != 'thin' else min(v, key=lambda q: q['size'])['size']} at {v[0]['at']} {v[0].get('note', '')}" for k, v in by.items()) or 'no fault'
    print(f"  {name}: {pieces} shell(s), {'x'.join('%.0f' % s for s in r['size'])} mm, thinnest wall {r.get('wall')}, widest bridge {r.get('bridge')}: {txt}")
    return r

"""Small helpers for this folder: boxes, prisms, sweeps, STL files and the repository's print check.

Needs numpy, scipy and manifold3d (pip). The print check also needs node and lab/engine/print.js.
Sizes are millimetres. Set ENGINE to the folder lab/engine if this folder was moved.
"""
import json, math, os, struct, subprocess, tempfile
import numpy as np
from manifold3d import Manifold, CrossSection

HERE = os.path.dirname(os.path.abspath(__file__))


def box(x0, x1, y0, y1, z0, z1):
    return Manifold.cube((x1 - x0, y1 - y0, z1 - z0)).translate((x0, y0, z0))


def prism(points, lo, hi, axis='z'):
    """Prism over an outline. axis z: points are (x,y). axis y: points are (x,z). axis x: points are (y,z)."""
    p = np.asarray(points, float)
    if axis == 'y': p = p[:, ::-1]                                  # (z,x), then z->x, x->y, y->z
    if np.dot(p[:, 0], np.roll(p[:, 1], -1)) < np.dot(p[:, 1], np.roll(p[:, 0], -1)): p = p[::-1]      # counter-clockwise
    m = CrossSection([p]).extrude(hi - lo).translate((0, 0, lo))
    if axis == 'z': return m
    if axis == 'x': return m.transform(np.array([[0, 0, 1, 0], [1, 0, 0, 0], [0, 1, 0, 0]], float))
    return m.transform(np.array([[0, 1, 0, 0], [0, 0, 1, 0], [1, 0, 0, 0]], float))


def move(m, x=0, y=0, z=0): return m.translate((float(x), float(y), float(z)))


def turn(m, axis, deg, at=(0, 0, 0)):
    a = np.asarray(axis, float); a /= np.linalg.norm(a); c, s = math.cos(math.radians(deg)), math.sin(math.radians(deg))
    K = np.array([[0, -a[2], a[1]], [a[2], 0, -a[0]], [-a[1], a[0], 0]]); R = np.eye(3) + s * K + (1 - c) * K @ K
    at = np.asarray(at, float); return m.transform(np.hstack([R, (at - R @ at)[:, None]]))


def shared(a, b):
    """Shared volume in cubic mm."""
    return (a ^ b).volume()


def gap(a, b, reach=2.0):
    return 0.0 if shared(a, b) > 1e-7 else a.min_gap(b, reach)


def stl(m, path):
    g = m.to_mesh(); v = np.asarray(g.vert_properties)[:, :3]; f = np.asarray(g.tri_verts)
    with open(path, 'wb') as h:
        h.write(b'test part, millimetres'.ljust(80, b' ')); h.write(struct.pack('<I', len(f)))
        for t in f:
            p = v[t]; n = np.cross(p[1] - p[0], p[2] - p[0]); L = np.linalg.norm(n); h.write(struct.pack('<12fH', *(n / L if L else n), *p.ravel(), 0))


def engine():
    for p in (os.environ.get('ENGINE', ''), os.path.join(HERE, '..', 'engine')):
        if p and os.path.exists(os.path.join(p, 'print.js')): return os.path.abspath(p)


def printable(name, m, grid=.2):
    """Print pose, lowest point at z = 0. Prints and returns the faults found by lab/engine/print.js."""
    shells = len(m.decompose())
    if engine() is None: print('  %s: print check skipped, lab/engine/print.js not found' % name); return None
    g = m.to_mesh(); v = np.asarray(g.vert_properties)[:, :3].astype(float); v -= [0, 0, v[:, 2].min()]
    with tempfile.NamedTemporaryFile('w', suffix='.json', delete=False) as h: json.dump({'name': name, 'v': v.tolist(), 'f': np.asarray(g.tri_verts).tolist()}, h)
    js = "const P=require(process.argv[1]);console.log(JSON.stringify(P.faults(JSON.parse(require('fs').readFileSync(process.argv[2])),{grid:+process.argv[3]})))"
    r = subprocess.run(['node', '-e', js, os.path.join(engine(), 'print.js'), h.name, str(grid)], capture_output=True, text=True); os.unlink(h.name)
    if r.returncode: raise RuntimeError(r.stderr[-500:])
    r = json.loads(r.stdout); by = {}
    for f in r['faults']: by.setdefault(f['kind'], []).append(f)
    text = '; '.join('%s x%d (%s at %s %s)' % (k, len(q), q[0]['size'], q[0]['at'], q[0].get('note', '')) for k, q in by.items()) or 'no fault'
    print('  %s: %d shell(s), %s mm, %.1f cm3, widest bridge %s: %s' % (name, shells, 'x'.join('%.0f' % s for s in r['size']), r['volume'], r['bridge'], text))
    r['shells'] = shells; return r

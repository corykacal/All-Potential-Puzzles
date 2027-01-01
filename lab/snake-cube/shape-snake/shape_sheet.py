#!/usr/bin/env python3
"""Design, check and draw the 36-cell target solids for Shape Snake.
Usage: python shape_sheet.py [all]
Writes shapes.json and shape_sheet.png beside this file. With "all", draws every
draft to all_shapes.png and leaves shapes.json alone.
Axes: z up; the viewer stands at -y; x runs left to right."""
import json, os, random, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))

def pic(rows, deep=2):
    """Extrude a front view (top row first)."""
    r = rows.split('/')
    return {(x, y, len(r)-1-i) for i, s in enumerate(r) for x, c in enumerate(s) if c == 'X' for y in range(deep)}

def box(x, y, z, a, b, c):
    return {(x+i, y+j, z+k) for i in range(a) for j in range(b) for k in range(c)}

def U(*parts):
    return set().union(*parts)

def round4(z, h=1):   # 4x4 slab without its corners
    return box(0, 0, z, 4, 4, h) - {(x, y, k) for x in (0, 3) for y in (0, 3) for k in range(z, z+h)}

def ring(z, h, n=3):
    return box(0, 0, z, n, n, h) - box(1, 1, z, n-2, n-2, h)

# id: (name, cells, score 1-10 or None for a draft, note)
D = {}
def add(i, name, cells, score=None, note=''):
    D[i] = (name, cells, score, note)

#DESIGNS
add('heart', 'heart', pic('XX.XX/XXXXX/XXXXX/.XXX./..X..'), 9, 'The brief\'s heart. Stands on a 1x2 tip, so it is tippy.')
add('giraffe', 'giraffe', pic('...XX/...X./...X./...X./...X./XXXX./XXXX./X..X./X..X.'), 10, 'Neck is 1x2 thick.')
add('chair', 'chair', U(box(0,0,2,4,3,1), box(0,2,3,4,1,3), box(0,0,0,1,3,2), box(3,0,0,1,3,2)), 10, 'Full 3D. Slab legs, one cube thick.')
add('dog', 'dog', pic('....XX./X...XXX/XXXXX../XXXXX../X...X..'), 9, 'Tail up, snout forward.')
add('duck', 'duck', pic('...XX./...XXX/X..XX./XXXXX./XXXXX.'), 9, 'Chunky, flat base, no thin limbs.')
add('plane', 'plane', U(box(0,0,0,8,2,1), box(4,-3,0,2,3,1), box(4,2,0,2,3,1), box(0,-1,0,2,1,1), box(0,2,0,2,1,1), box(0,0,1,1,2,2)), 9, 'Full 3D. Best seen from above.')
add('cactus', 'cactus', pic('..X../X.X../X.X.X/X.X.X/XXX.X/..XXX/..X../..X..'), 9, 'Stands on a 1x2 foot, so it is tippy.')
add('tree', 'tree', pic('..X../.XXX./XXXXX/.XXX./XXXXX/..X..'), 9, 'Christmas tree. 1x2 foot.')
add('umbrella', 'umbrella', pic('..XXX../XXXXXXX/...X.../...X.../...X.../.X.X.../.XXX...'), 9, 'Hooked handle is the foot.')
add('boat', 'boat', U(pic('...X.../..XX.../.XXX.../XXXX.../...X.../XXXXXXX')), 9, 'Sailing boat, flat hull.')
add('sofa', 'sofa', U(box(0,0,0,6,4,1), box(0,3,1,6,1,1), box(0,0,1,1,3,1), box(5,0,1,1,3,1)), 8, 'Full 3D.')
add('armchair', 'armchair', U(box(0,0,0,4,3,2), box(0,2,2,4,1,2), box(0,0,2,1,2,1), box(3,0,2,1,2,1)), 9, 'Full 3D, very solid.')
add('bed', 'bed', U(box(0,0,0,6,4,1), box(0,0,1,1,4,2), box(5,0,1,1,4,1)), 8, 'Full 3D.')
add('bench', 'bench', U(box(0,0,1,8,2,1), box(0,1,2,8,1,2), box(0,0,0,1,2,1), box(7,0,0,1,2,1)), 8, 'Full 3D.')
add('key', 'key', pic('XXX....../X.XXXXXXX/XXX...X.X/......X.X'), 9, 'The hole in the bow shows.')
add('mug', 'mug', U(ring(0,4), {(3,1,3),(4,1,3),(4,1,2),(4,1,1)}), 8, 'Full 3D. Hollow, no floor; hook handle.')
add('cat', 'cat', pic('X...X.X/X...XXX/X...XXX/XXXXX../X...X..'), 8, 'Tall tail, two ears.')
add('dinosaur', 'dinosaur', pic('......XX/......X./......X./XXXXXXX./..XXXXX./..X...X.'), 8, 'Long neck and tail.')
add('trex', 'T-rex', pic('...XXX/...XX./X..XXX/XXXXX./..X.X./..X.X.'), 8, 'Jaw and short arm are two pairs of cubes.')
add('camel', 'camel', pic('......XX/.X.X..X./XXXXXXX./.XXXX.../.X..X...'), 8, 'Two humps.')
add('train', 'train', pic('.X..XXX/.X..X.X/XXXXXXX/XX..XX.'), 7, 'Steam engine: funnel, cab window, wheels.')
add('arrow', 'arrow', pic('..XX../.XXXX./XXXXXX/..XX../..XX../..XX..'), 9, 'Chunky.')
add('E', 'E', pic('XXXXX/XX.../XXXX./XX.../XXXXX'), 10, 'Letter.')
add('T', 'T', pic('XXXXXX/XXXXXX/..XX../..XX../..XX..'), 10, 'Letter.')
add('A', 'A', pic('.XX./XXXX/X..X/XXXX/X..X/X..X/X..X'), 8, 'Letter.')
#END

def nbrs(c):
    x, y, z = c
    return ((x+1,y,z),(x-1,y,z),(x,y+1,z),(x,y-1,z),(x,y,z+1),(x,y,z-1))

def connected(S):
    S = set(S); st = [S.pop()]
    while st:
        for n in nbrs(st.pop()):
            if n in S: S.remove(n); st.append(n)
    return not S

def ham_dfs(S, rng, limit=4000):
    N = {c: [n for n in nbrs(c) if n in S] for c in S}
    budget = [limit]
    def go(path, left):
        if not left: return path
        budget[0] -= 1
        if budget[0] < 0: return None
        cur = path[-1]
        ones = [c for c in left if sum(n in left or n == cur for n in N[c]) < 2]
        if len(ones) > 1 or any(not any(n in left or n == cur for n in N[c]) for c in ones): return None
        if not connected(left): return None
        opts = [n for n in N[cur] if n in left]
        rng.shuffle(opts); opts.sort(key=lambda c: sum(n in left for n in N[c]))
        for o in opts:
            r = go(path+[o], left-{o})
            if r: return r
            if budget[0] < 0: return None
    st = sorted(S); rng.shuffle(st); st.sort(key=lambda c: len(N[c]))
    return go([st[0]], S-{st[0]})

def ham_sat(S):
    """Exact: returns a path, or None when none exists."""
    from pysat.solvers import Cadical153
    from pysat.card import CardEnc
    S = sorted(S); n = len(S); ix = {c: i for i, c in enumerate(S)}
    v = lambda i, t: i*n+t+1
    top = n*n
    with Cadical153() as s:
        for g in [[v(i, t) for t in range(n)] for i in range(n)] + [[v(i, t) for i in range(n)] for t in range(n)]:
            e = CardEnc.equals(g, 1, top_id=top, encoding=1); top = max(top, e.nv)
            for cl in e.clauses: s.add_clause(cl)
        for i, c in enumerate(S):
            ns = [ix[m] for m in nbrs(c) if m in ix]
            for t in range(n-1): s.add_clause([-v(i, t)] + [v(j, t+1) for j in ns])
            for t in range(1, n): s.add_clause([-v(i, t)] + [v(j, t-1) for j in ns])
        if not s.solve(): return None
        m = set(l for l in s.get_model() if l > 0)
        return [S[i] for t in range(n) for i in range(n) if v(i, t) in m]

def check(S):
    """-> (problem or '', path)"""
    if len(S) != 36: return f'{len(S)} cells', None
    if not connected(S): return 'not connected', None
    b = Counter(sum(c) % 2 for c in S)
    if b[0] != 18: return f'colours {b[0]}/{b[1]}', None
    rng = random.Random(1)
    p = None
    for _ in range(12):
        p = ham_dfs(set(S), rng, 300)
        if p: break
    p = p or ham_sat(S)
    if not p: return 'no Hamiltonian path', None
    assert len(set(p)) == 36 and set(p) == set(S) and all(b in nbrs(a) for a, b in zip(p, p[1:]))
    return '', p

def stands(S):
    """Centre of mass over the convex footprint of the bottom layer."""
    from shapely.geometry import MultiPoint, Point
    f = [(x+a, y+b) for x, y, z in S if z == 0 for a in (0, 1) for b in (0, 1)]
    n = len(S)
    return MultiPoint(f).convex_hull.buffer(-.15).contains(Point(sum(c[0]+.5 for c in S)/n, sum(c[1]+.5 for c in S)/n))

def sheet(items, out, cols=6, px=330):
    """Painter's-order cube drawing (no GPU needed), one colour, shaded by face."""
    from PIL import Image, ImageDraw
    import numpy as np
    q = 2; W = px*q
    im = Image.new('RGB', (W*cols, W*-(-len(items)//cols)), 'white'); d = ImageDraw.Draw(im)
    v = np.array([.55, -1, .5]); v /= np.linalg.norm(v)          # towards the eye
    r = np.cross((0, 0, 1), v); r /= np.linalg.norm(r); u = np.cross(v, r)
    faces = [((1,0,0), [(1,0,0),(1,1,0),(1,1,1),(1,0,1)], (176,98,30)),
             ((0,-1,0), [(0,0,0),(1,0,0),(1,0,1),(0,0,1)], (226,140,54)),
             ((0,0,1), [(0,0,1),(1,0,1),(1,1,1),(0,1,1)], (250,190,110))]
    for k, (label, S) in enumerate(items):
        ox, oy = W*(k % cols), W*(k//cols)
        pts = np.array([(c[0]+a, c[1]+b, c[2]+e) for c in S for a in (0,1) for b in (0,1) for e in (0,1)], float)
        X, Y = pts@r, pts@u
        sc = min(W*.9/(X.max()-X.min()), W*.8/(Y.max()-Y.min()), W*.13)
        cx, cy = (X.max()+X.min())/2, (Y.max()+Y.min())/2
        for c in sorted(S, key=lambda c: (c[2], -c[1], c[0])):
            for n, q4, col in faces:
                if tuple(c[i]+n[i] for i in range(3)) in S: continue
                P = np.array([[c[i]+w[i] for i in range(3)] for w in q4], float)
                d.polygon([(ox+W/2+(t@r-cx)*sc, oy+W*.54-(t@u-cy)*sc) for t in P], fill=col, outline=(110,60,15), width=q)
        d.text((ox+12, oy+8), label, fill='black', font_size=17*q)
    im.resize((im.width//q, im.height//q), Image.LANCZOS).save(out)

def main():
    everything = len(sys.argv) > 1
    good, rec = [], []
    for i, (name, S, score, note) in D.items():
        S = {tuple(c) for c in S}
        lo = [min(c[k] for c in S) for k in range(3)]
        S = {tuple(c[k]-lo[k] for k in range(3)) for c in S}
        bad, path = check(S)
        st = stands(S)
        print(f'{i:12} {bad or "ok":22} {"stands" if st else "FALLS"} score {score}')
        if everything: good.append((i+(' BAD '+bad if bad else ''), S)); continue
        if bad: sys.exit(f'{i}: {bad}')
        good.append((f'{name} {score}', S))
        rec.append(dict(id=i, name=name, cells=[list(c) for c in sorted(S)], score=score,
                        note=note + ('' if st else ' Needs a stand or lies flat.')))
    if not everything:
        with open(os.path.join(HERE, 'shapes.json'), 'w') as f:
            f.write('[\n' + ',\n'.join(json.dumps(r) for r in rec) + '\n]\n')
    sheet(good, 'all_shapes.png' if everything else os.path.join(HERE, 'shape_sheet.png'))

if __name__ == '__main__': main()

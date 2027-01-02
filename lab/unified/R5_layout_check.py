#!/usr/bin/env python3
"""R5 referee check 4: the solid layout of ray_hardware.md ("Joining the solids").

Exact rational boxes for everything except the slanted rods.  Random bank lists (which
body is on which side), random field counts, random rod directions with both signs of the
vertical component.  For the lists used by the four-mover and the six-mover machines:

  1. every pair of boxes on two different bodies stays disjoint for all registered
     translations (each body moves in [-1,1]^3; the enclosure is fixed), except that a
     ring may touch its own tray at the ends of its stroke;
  2. every body is connected through positive-volume overlaps;
  3. inside a bank, rods, terminal attachments and backings of the two sides can only meet
     rod against rod (the intended contact), for all displacements with sup norm <= 2;
  4. every moving post end is above the shell.

With a second argument one clause of the recipe is broken on purpose (L: banks too close,
post: posts in the plane of the trunks, shaft: no central hole big enough, rod: H too small)
and the check must fail.

Usage: python3 -B R5_layout_check.py [trials] [L|post|shaft|rod]
"""
import random
import sys
from fractions import Fraction as Fr

B = Fr(50)
BREAK = None


def box(x0, x1, y0, y1, z0, z1):
    assert x0 < x1 and y0 < y1 and z0 < z1
    return (x0, x1, y0, y1, z0, z1)


def gap(a, b):
    """largest separation along an axis (negative = penetration)"""
    return max(max(a[2*i]-b[2*i+1], b[2*i]-a[2*i+1]) for i in range(3))


def connected(boxes):
    n = len(boxes)
    seen, todo = {0}, [0]
    while todo:
        i = todo.pop()
        for j in range(n):
            if j not in seen and gap(boxes[i], boxes[j]) < 0:
                seen.add(j)
                todo.append(j)
    return len(seen) == n


def field_check(rng, ez_max, H):
    """One opposed rod pair.  Patches are boxes inside the cube of radius 7 (any convex patch
    of that radius is contained in such a box).  Returns nothing, asserts clearances."""
    e = [Fr(rng.randrange(-1000, 1001), 1000) for _ in range(3)]
    k = rng.randrange(2)
    e[k] = Fr(rng.choice([-1, 1]))
    e[2] = Fr(rng.randrange(-1000, 1001), 1000)*ez_max
    lo = [Fr(rng.randrange(-700, 650), 100) for _ in range(3)]
    hi = [l+Fr(rng.randrange(1, 50), 100) for l in lo]
    s = 1 if e[k] > 0 else -1

    def ext(axis, sign, a, b, side):
        """range of sign*coordinate over side*(Q/2 + [a,b]e), side = +1 (second) or -1 (first)"""
        vals = []
        for q in (lo[axis]/2, hi[axis]/2):
            for t in (a, b):
                vals.append(sign*side*(q+t*e[axis]))
        return min(vals), max(vals)
    # signed horizontal coordinate in which e has component one
    first_att = ext(k, s, 9*B, 10*B, -1)
    second_att = ext(k, s, 9*B, 10*B, 1)
    first_rod = ext(k, s, 0, 10*B, -1)
    second_rod = ext(k, s, 0, 10*B, 1)
    assert second_rod[0]-first_att[1] > 2          # first attachment against the opposing rod
    assert second_att[0]-first_att[1] > 2          # attachment against attachment
    assert second_att[0]-first_rod[1] > 2
    # vertical: no feature reaches the opposite backing; attachments reach their own
    zf = ext(2, 1, 0, 10*B, -1)
    zs = ext(2, 1, 0, 10*B, 1)
    assert zf[1] < H-B-2 and zs[0] > -H+B+2
    assert zf[0] > -H+B+2 and zs[1] < H-B-2        # rods end before their own backing too
    # horizontal footprint stays within 11 B of the field origin
    for ax in (0, 1):
        for side in (1, -1):
            r = ext(ax, 1, 0, 10*B, side)
            assert -11*B < r[0] and r[1] < 11*B


def layout(n, banks, rng, F=None, ez=None):
    """n movers 1..n, enclosure 0. banks = list of (first body, second body).
    F = numbers of fields and ez = largest |e_z|; random when not given."""
    N = len(banks)
    if ez is None:
        ez = Fr(rng.choice([0, 1, 3, 20]))
    H = 10*B*ez+10*B+1
    if BREAK == 'rod':
        H = 10*B*ez-B
        ez = ez or Fr(1)
    F = F or [rng.randrange(1, 9) for _ in banks]
    for _ in range(40):
        field_check(rng, ez, H)
    X = max(100*B*(f-1)+20*B for f in F)+20*B
    L = 10*X+1 if BREAK != 'L' else 2*X
    v = [(L*h, L*h*h, L*h**3) for h in range(1, N+1)]
    ztop = max(c[2] for c in v)+H+2*B
    zs = [ztop+10*B*(k+1) for k in range(n+1)]                # 0 is the enclosure
    zr = [None]+[zs[n]+10*B*(i+1) for i in range(1, n+1)]
    zlow = min(c[2] for c in v)-H-B
    # R chosen last
    far = max(max(abs(c) for c in w) for w in v)+zr[n]+abs(zlow)+X+100*B*9
    R = 100*far*3
    bod = {k: [] for k in range(n+1)}
    tag = {k: [] for k in range(n+1)}

    def put(k, name, *b):
        bod[k].append(box(*b))
        tag[k].append(name)
    masts = {k: [] for k in range(n+1)}
    rods = []
    for h, ((p, s), f, (x, y, z)) in enumerate(zip(banks, F, v)):
        x1 = x+100*B*(f-1)
        put(p, ('low', h), x-20*B, x1+20*B, y-20*B, y+20*B, z-H-B, z-H+B)
        put(s, ('up', h), x-20*B, x1+20*B, y-20*B, y+20*B, z+H-B, z+H+B)
        put(p, ('lowbeam', h), x-X-1, x-20*B+1, y-1, y+1, z-H-1, z-H+1)
        put(s, ('upbeam', h), x1+20*B-1, x+X+1, y-1, y+1, z+H-1, z+H+1)
        put(p, ('mast', h), x-X-1, x-X+1, y-1, y+1, z-H-1, zs[p]+1)
        put(s, ('mast', h), x+X-1, x+X+1, y-1, y+1, z+H-1, zs[s]+1)
        masts[p].append((x-X, y))
        masts[s].append((x+X, y))
        # all rods and attachments of this bank, both bodies, strictly between the backings
        rods.append((h, p, s, box(x-11*B, x1+11*B, y-11*B, y+11*B, z-H, z+H)))
    for k in range(n+1):
        for x, y in masts[k]:
            put(k, ('ybeam', x), x-1, x+1, -B-1, y+1, zs[k]-1, zs[k]+1)
        xs = [x for x, _ in masts[k]]
        if k == 0:
            put(0, ('trunk',), min(xs)-1, R+2*B, -B-1, -B+1, zs[0]-1, zs[0]+1)
        else:
            put(k, ('trunk',), -10*B*k-1, max(xs)+1, -B-1, -B+1, zs[k]-1, zs[k]+1)
            put(k, ('short',), -10*B*k-1, -10*B*k+1, -3*B-1, -B+1, zs[k]-1, zs[k]+1)
            q = Fr(1, 4)
            yp = -3*B if BREAK != 'post' else -B
            put(k, ('post',), -10*B*k-q, -10*B*k+q, yp-q, yp+q, zs[k]-1, zr[n]+8*B)
            put(k, ('bridge',), -10*B*k-2*q, -10*B*k+2*q, -3*R/4, -3*B+2*q, zr[k]-2*q, zr[k]+2*q)
            for name, b in (('ring E', (R/2, R, -R, R)), ('ring W', (-R, -R/2, -R, R)),
                            ('ring N', (-R, R, R/2, R)), ('ring S', (-R, R, -R, -R/2))):
                put(k, (name,), *b, zr[k]-1, zr[k]+1)
    # shell: full-height walls, tray layers, intervening layers and caps
    zb, zt = zlow-4*B, zr[n]+4*B
    O = R+3*B

    def frame(name, inner, z0, z1):
        put(0, (name, 'E'), inner, O, -O, O, z0, z1)
        put(0, (name, 'W'), -O, -inner, -O, O, z0, z1)
        put(0, (name, 'N'), -O, O, inner, O, z0, z1)
        put(0, (name, 'S'), -O, O, -O, -inner, z0, z1)
    hole = R/3 if BREAK != 'shaft' else 15*B
    frame('wall', R+1, zb, zt)
    cur = zb
    for i in range(1, n+1):
        frame(f'shelf{i}', hole, cur, zr[i]-2)
        frame(f'tray{i}', R+1, zr[i]-2, zr[i]+2)
        cur = zr[i]+2
    frame('cap', hole, cur, zt)
    # 1. clearances
    pairs = 0
    tight = None
    for a in range(n+1):
        for b in range(a+1, n+1):
            need = 1 if a == 0 else 2
            for i, P in enumerate(bod[a]):
                for j, Q in enumerate(bod[b]):
                    g = gap(P, Q)
                    pairs += 1
                    ring = a == 0 and tag[b][j][0].startswith('ring')
                    assert g >= need if ring else g > need, (a, tag[a][i], b, tag[b][j], float(g))
                    if not ring and (tight is None or g-need < tight[0]):
                        tight = (g-need, a, tag[a][i], b, tag[b][j])
    # rods of a bank against everything except the two backings of the same bank
    for h, p, s, b in rods:
        for k in range(n+1):
            for t, Q in zip(tag[k], bod[k]):
                if t in (('low', h), ('up', h)):
                    continue
                if k in (p, s):
                    # same body or its partner: must also be clear, since the partner's
                    # masts and beams could otherwise meet the rods
                    assert gap(b, Q) > 2, (h, k, t)
                else:
                    assert gap(b, Q) > 2, (h, k, t)
        for h2, p2, s2, b2 in rods:
            if h2 != h:
                assert gap(b, b2) > 2
    # 2. connectivity
    for k in range(n+1):
        assert connected(bod[k]), k
    # 4. posts
    for k in range(1, n+1):
        post = bod[k][tag[k].index(('post',))]
        assert post[5]-zt > 1
    # the working box: displacement of a bank origin is at most 2(1+8/R) + (6/R)*far < 6
    assert 2*(1+8/R)+6*far/R < 6
    return pairs, tight


def four(rng):
    """bank list of the four-mover machine: U1,U2,U3 = 1,2,3 and C = 4"""
    M = [rng.randrange(1, 5) for _ in range(3)]
    banks = []
    for i in range(3):
        banks += [(i+1, 0)]*(3*M[i]+1)
    banks += [(4, 1)]*4+[(4, 2)]*4+[(4, 3)]
    banks += [(4, 0)]*rng.randrange(1, 6)
    banks += [(1, 2), (1, 3), (2, 3)]
    rng.shuffle(banks)
    return 4, banks


def six(rng):
    """plus W1, W2 = 5, 6"""
    n, banks = four(rng)
    for i in (1, 2):
        banks += [(4+i, 0)]*(3*rng.randrange(1, 4)+1)+[(i, 4+i)]
    rng.shuffle(banks)
    return 6, banks


if __name__ == '__main__':
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    if len(sys.argv) > 2:
        BREAK = sys.argv[2]
        try:
            n, banks = four(random.Random(7))
            layout(n, banks, random.Random(7))
            print('BROKEN', BREAK, 'not noticed')
        except AssertionError as e:
            print('BROKEN', BREAK, 'noticed:', str(e)[:150])
        sys.exit()
    rng = random.Random(7)
    for name, mk in (('four movers', four), ('six movers', six)):
        tot = 0
        sizes = []
        worst = None
        for _ in range(T):
            n, banks = mk(rng)
            p, t = layout(n, banks, rng)
            tot += p
            sizes.append(len(banks))
            if worst is None or t[0] < worst[0]:
                worst = t
        print(f"{name}: {T} random layouts, {min(sizes)}-{max(sizes)} banks, {tot} box pairs clear, "
              f"all bodies connected; smallest spare clearance beyond the stroke {float(worst[0]):.3f} "
              f"at {worst[1:]}")

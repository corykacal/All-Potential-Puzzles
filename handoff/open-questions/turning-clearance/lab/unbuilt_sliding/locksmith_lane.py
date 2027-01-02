"""Locksmith: one lane in the plane. Does a sliding peg obey the rule once the parts are loose, and can it jam?

Run: python locksmith_lane.py            (needs numpy, about 20 s)
x runs across the slot, z down the slot, millimetres. The slot walls carry rails. The key is thinner than the slot by
`clear` on each side and may shift freely. The peg slides across the key between two stops, `stroke` apart. There is no
click: the peg stays where it was last pushed. A lane is a word such as ".rl": one letter per depth, l = rail on the left
wall, r = rail on the right wall. A rail has square ends at the two mouths and ramps everywhere else.
"""
import itertools, math, os, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'engine', 'search'))

BASE = dict(stroke=4.0, rail=4.3, groove=4.7, clear=.3, recess=.5, cover=1.2, collar=1.2, tall=6.0, chamfer=.8,
            ramp=30.0, plateau=1.0, pitch=12.5, lead=.5, e_rail=0.0, e_peg=0.0, e_slot=0.0)
DZ = .05


def sizes(p):
    thick = p['stroke'] + p['collar'] + 2 * p['cover'] + 2 * p['groove']
    return thick, thick - 2 * p['recess'] - p['stroke'] + p['e_peg'], thick + 2 * p['clear'] + p['e_slot']


def rails(word, p):
    """Rail heights on both walls along z, sampled every DZ. z = 0 is the upper mouth."""
    P = p['pitch']; n = len(word); z = np.arange(-15, n * P + 15 + DZ, DZ).round(6); t = math.tan(math.radians(p['ramp'])); top = p['rail'] + p['e_rail']
    out = []
    for side in 'lr':
        h = np.zeros_like(z)
        for i, c in enumerate(word):
            if c != side: continue
            a, b = (i + .5) * P - p['plateau'], (i + .5) * P + p['plateau']
            up = np.minimum(1, np.maximum(0, 1 - np.maximum(a - z, z - b) * t / top)) * top
            # square ends at the mouths, with a small lead-in on the inner corner
            if i == 0: up = np.where((z >= 0) & (z < a), np.minimum(top, top - p['lead'] + np.maximum(0, z) * t), np.where(z < 0, 0, up))
            if i == n - 1: up = np.where((z <= n * P) & (z > b), np.minimum(top, top - p['lead'] + np.maximum(0, n * P - z) * t), np.where(z > n * P, 0, up))
            # the same rail twice in a row runs straight on
            if i and word[i - 1] == side: up = np.where((z > (i - .5) * P) & (z < (i + .5) * P), top, up)
            h = np.maximum(h, up)
        out.append(h)
    return z, out[0], out[1]


def bounds(word, p):
    """Lowest and highest peg offset at each depth for a key shift of 0. A shift c of the key moves both by -c."""
    thick, peg, slot = sizes(p); z, L, R = rails(word, p)
    k = int(round(p['tall'] / 2 / DZ)); dz = np.arange(-k, k + 1) * DZ; tip = np.maximum(0, np.abs(dz) - (p['tall'] / 2 - p['chamfer']))
    def crest(h):
        pad = np.pad(h, k); return np.max(np.lib.stride_tricks.sliding_window_view(pad, 2 * k + 1) - tip, axis=1)
    # peg centre sits at slot/2 + c + u, its tips at peg/2 from there
    return z, crest(L) + peg / 2 - slot / 2, slot / 2 - peg / 2 - crest(R), (slot - thick) / 2


def drive(word, p, start, path, slope=1.3, shifts=5):
    """Push the key along the depths in `path`. `start` is an interval of peg offsets. Returns (interval, last depth, squeeze).
    Any shift of the key is allowed at any moment, so the interval holds every place the peg may end up."""
    z, lo, hi, c = bounds(word, p); s = p['stroke'] / 2; C = np.linspace(-c, c, shifts); a, b = start; at = path[0]; tight = 9.0
    for target in path[1:]:
        step = 1 if target > at else -1
        i, j = int(round((at - z[0]) / DZ)), int(round((target - z[0]) / DZ))
        while i != j:
            k = i + step; la = np.maximum(lo[k] - C, -s); hb = np.minimum(hi[k] - C, s); ok = la <= hb + 1e-9
            tight = min(tight, float((min(hi[k] + c, s) - max(lo[k] - c, -s))))
            if not ok.any(): return (a, b), z[i], tight
            limit = slope * DZ + 2 * c if abs(lo[k] - lo[i]) < slope * DZ and abs(hi[k] - hi[i]) < slope * DZ else -1
            if limit < 0:       # a square end: the peg must already stand clear of it for some shift of the key
                can = [(max(a, x), min(b, y)) for x, y, o in zip(la, hb, ok) if o and max(a, x) <= min(b, y)]
                if not can: return (a, b), z[i], tight
                a, b = min(x for x, _ in can), max(y for _, y in can)
            else:
                ends = [(min(max(a, x), y), min(max(b, x), y)) for x, y, o in zip(la, hb, ok) if o]
                a, b = min(x for x, _ in ends), max(y for _, y in ends)
            i = k
        at = target
    return (a, b), at, tight


def check(p, depth):
    """Every word of this depth, both mouths, both pegs. Returns the worst push, worst stop and any breach of the rule."""
    s = p['stroke'] / 2; n = depth; P = p['pitch']; top, bot = -8.0, n * P + 8.0
    # how far a ramp surely pushes the peg
    (a, b), _, _ = drive('.l.', p, (-s, -s), (top, 3 * P + 8)); push = a
    bad = []; tight = 9.0; far = 0.0
    for word in map(''.join, itertools.product('.lr', repeat=n)):
        for ends, cells in (((top, bot), word), ((bot, top), word[::-1])):
            for peg in 'LR':
                first = (-s, -push) if peg == 'L' else (push, s)
                (a, b), z, t = drive(word, p, first, ends)
                stopped = (peg == 'L' and cells[0] == 'l') or (peg == 'R' and cells[0] == 'r')
                went = abs(z - ends[0]) if z != ends[1] else None
                if stopped:
                    if went is None or went > 8.0 - p['tall'] / 2 + 1.5: bad.append((word, peg, 'not stopped', went))
                    else: far = max(far, went - 8.0 + p['tall'] / 2)
                    continue
                if went is not None: bad.append((word, peg, 'stuck', z)); continue
                want = peg
                for c in cells: want = 'R' if c == 'l' else 'L' if c == 'r' else want
                if (want == 'L' and b > -push + 1e-6) or (want == 'R' and a < push - 1e-6): bad.append((word, peg, 'ends at', (a, b)))
                tight = min(tight, t)
    return dict(push=push, squeeze=tight, bad=bad, creep=far)


def reversals(p, depth):
    """Turn back at every half pitch. The peg must obey the last rail it met."""
    s = p['stroke'] / 2; n = depth; P = p['pitch']; bad = 0; runs = 0; (push, _), _, _ = drive('.l.', p, (-s, -s), (-8, 3 * P + 8))
    for word in map(''.join, itertools.product('.lr', repeat=n)):
        for peg in 'LR':
            if word[0] == ('l' if peg == 'L' else 'r'): continue
            for turn in range(n):
                runs += 1; (a, b), z, _ = drive(word, p, (-s, -push) if peg == 'L' else (push, s), (-8.0, (turn + .5) * P, -8.0)); want = peg
                for c in word[:turn + 1] + word[:turn + 1][::-1]: want = 'R' if c == 'l' else 'L' if c == 'r' else want
                if z != -8.0 or (b > -push + 1e-6 if want == 'L' else a < push - 1e-6): bad += 1
    return runs, bad


def jam(p):
    """Largest friction number at which a push on the key still drives the peg over a ramp.
    The ramp presses on the tip with normal force 1, leaning `ramp` from the slot. The key holds the peg at two edges,
    `guide` apart, and the tip stands `reach` beyond the nearer one. Both edges rub."""
    a = math.radians(p['ramp']); guide = p['stroke'] + p['collar'] + 2 * p['cover']; reach = p['groove'] - p['recess']
    f = lambda m: math.cos(a) - m * math.sin(a) - m * (math.sin(a) + m * math.cos(a)) * (1 + 2 * reach / guide)
    lo, hi = 0.0, 3.0
    for _ in range(60):
        m = (lo + hi) / 2; lo, hi = (m, hi) if f(m) > 0 else (lo, m)
    return lo


PICK = dict(BASE, ramp=22.0, cover=2.0, pitch=17.0, lead=.2)      # the sizes chosen below


def shortest(p, need=.1):
    for pitch in np.arange(8, 26, .5):
        r = check(dict(p, pitch=float(pitch)), 2)
        if not r['bad'] and r['squeeze'] > need: return float(pitch), r
    return None, None


def main():
    print('first sizes: key %.1f thick, peg %.1f long, slot %.1f' % sizes(BASE))
    for name, lead, chamfer in (('large chamfers', 1.3, 1.5), ('small chamfers', .5, .8), ('no chamfers', 0.0, 0.0)):
        r = check(dict(BASE, lead=lead, chamfer=chamfer, e_rail=.2, e_slot=-.2), 2)
        print('  %s (mouth %.1f, peg %.1f), rails 0.2 too tall, slot 0.2 too narrow: %d breaches %s' % (name, lead, chamfer, len(r['bad']), r['bad'][:1]))
    for cover in (1.2, 2.0):
        for ramp in (30, 25, 22, 20):
            p = dict(BASE, ramp=ramp, cover=cover); pitch, r = shortest(p)
            print('  cover %.1f, ramp %d deg: jams from friction %.2f, shortest pitch %s mm, key %.1f thick' % (cover, ramp, jam(p), pitch, sizes(p)[0]))
    print('chosen: %s' % {k: PICK[k] for k in ('ramp', 'cover', 'pitch', 'lead', 'chamfer')}, 'key %.1f, peg %.1f, slot %.1f' % sizes(PICK), 'jams from friction %.2f' % jam(PICK))
    n = 0; worst = [9, 9]; broke = []
    for clear in (.2, .3, .4):
        for er, ep, es in itertools.product((-.2, 0, .2), repeat=3):
            p = dict(PICK, clear=clear, e_rail=er, e_peg=ep, e_slot=es); r = check(p, 2); n += 1
            worst = [min(worst[0], r['push'] + p['stroke'] / 2), min(worst[1], r['squeeze'])]
            if r['bad']: broke.append((clear, er, ep, es, r['bad'][0]))
    print('  size errors of 0.2 mm, gaps 0.2 to 0.4: %d cases, %d break the rule, least sure push %.2f mm, least squeeze gap %.2f mm' % (n, len(broke), *worst)); print('  ', broke[:4])
    for depth in (3, 4): r = check(PICK, depth); print('  all %d words of depth %d, both mouths, both pegs: %d breaches' % (3 ** depth, depth, len(r['bad'])))
    print('  turning back at every depth: %d runs, %d breaches' % reversals(PICK, 3))


if __name__ == '__main__': main()

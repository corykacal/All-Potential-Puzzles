"""What small windows show of a puzzle that is moved by turns.

A puzzle has places. A turn carries the sticker on place i to place turn[i]. Nothing is ever
blocked. Windows show the stickers on a few places.

    python -B lab/windows_on_turns.py            the small tables
    python -B lab/windows_on_turns.py cube2      a 2 by 2 by 2 cube with one window
    python -B lab/windows_on_turns.py cube3      a 3 by 3 by 3 cube with two windows
    python -B lab/windows_on_turns.py pair       one list that serves both windows of that cube
    python -B lab/windows_on_turns.py careful    how soon a careful player knows the small cube
    python -B lab/windows_on_turns.py objects    small puzzles one could build
    python -B lab/windows_on_turns.py rings      two crossing rings with one window
    python -B lab/windows_on_turns.py machines   slowest small machines that never block

The places whose stickers are known after some turns form a set K. At first K is the set of the
windows. A turn m changes K into m(K) together with the windows. `learn` searches these sets
breadth first, so the lists it returns are shortest. Needs numpy.
"""
from itertools import combinations, permutations, product
import sys

import numpy as np

# ---------- turns, orbits, number of states ----------


def orbits(turns, n):
    seen, out = set(), []
    for a in range(n):
        if a in seen:
            continue
        orb, todo = {a}, [a]
        for x in todo:
            for t in turns:
                if t[x] not in orb:
                    orb.add(t[x])
                    todo.append(t[x])
        seen |= orb
        out.append(sorted(orb))
    return out


def after(p, q):
    """First p, then q."""
    return tuple(q[x] for x in p)


def inverse(p):
    out = [0]*len(p)
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


def order(gens):
    """Number of permutations generated, by the method of Schreier and Sims."""
    n = len(gens[0])
    one = tuple(range(n))
    base, strong, trans = [], [], []

    def rebuild(i):
        gs = [g for g in strong if all(g[b] == b for b in base[:i])]
        tr, todo = {base[i]: one}, [base[i]]
        for x in todo:
            for g in gs:
                if g[x] not in tr:
                    tr[g[x]] = after(tr[x], g)
                    todo.append(g[x])
        trans[i] = tr
        return gs

    def sift(g):
        for i, b in enumerate(base):
            if g[b] not in trans[i]:
                return g, i
            g = after(g, inverse(trans[i][g[b]]))
        return g, len(base)

    def add(g):
        strong.append(g)
        if all(g[b] == b for b in base):
            base.append(next(x for x in range(n) if g[x] != x))
            trans.append({})

    for g in gens:
        if g != one:
            add(tuple(g))
    if not base:
        return 1
    for i in range(len(base)):
        rebuild(i)
    i = len(base)-1
    while i >= 0:
        gs = rebuild(i)
        found = False
        for x, u in list(trans[i].items()):
            for g in gs:
                s = after(after(u, g), inverse(trans[i][g[x]]))
                if s == one:
                    continue
                r, _ = sift(s)
                if r != one:
                    add(r)
                    for j in range(len(base)):
                        rebuild(j)
                    i = len(base)-1
                    found = True
                    break
            if found:
                break
        if not found:
            i -= 1
    out = 1
    for tr in trans:
        out *= len(tr)
    return out


def restrict(turns, places):
    """The same turns on some of the places. The places must be a union of orbits."""
    name = {p: i for i, p in enumerate(places)}
    return [tuple(name[t[p]] for p in places) for t in turns]


def group(gens):
    one = tuple(range(len(gens[0])))
    seen, todo = {one}, [one]
    for g in todo:
        for t in gens:
            h = after(g, t)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return todo


# ---------- shortest lists of turns that show enough ----------

CHUNK = 12


def image_tables(turn):
    n = len(turn)
    out = []
    for lo in range(0, n, CHUNK):
        k = min(CHUNK, n-lo)
        tab = np.zeros(1 << k, np.uint32)
        for b in range(k):
            tab[1 << b: 2 << b] = tab[: 1 << b] | np.uint32(1 << turn[lo+b])
        out.append((lo, (1 << k)-1, tab))
    return out


def move_sets(tables, sets):
    out = np.zeros(len(sets), np.uint32)
    for lo, mask, tab in tables:
        out |= tab[(sets >> np.uint32(lo)) & np.uint32(mask)]
    return out


def popcount(a):
    return np.bitwise_count(a)


def learn(turns, n, windows, done, keep_path=True):
    """Shortest list of turns (as indices) after which done(known sets) holds, or None."""
    win = np.uint32(sum(1 << w for w in windows))
    tabs = [image_tables(t) for t in turns]
    visited = np.zeros(1 << n, bool)
    layers = [np.array([win], np.uint32)]
    visited[win] = True
    while len(layers[-1]):
        good = done(layers[-1])
        if good.any():
            goal = layers[-1][np.argmax(good)]
            if not keep_path:
                return len(layers)-1
            path = []
            for layer in reversed(layers[:-1]):
                for i, t in enumerate(tabs):
                    hit = (move_sets(t, layer) | win) == goal
                    if hit.any():
                        path.append(i)
                        goal = layer[np.argmax(hit)]
                        break
            return path[::-1]
        new = []
        for t in tabs:
            img = np.unique(move_sets(t, layers[-1]) | win)
            img = img[~visited[img]]
            visited[img] = True
            new.append(img)
        layers.append(np.concatenate(new))
    return None


def all_seen(places, spare=0):
    """Every one of these places is known, except at most `spare`."""
    mask = np.uint32(sum(1 << p for p in places))
    size = len(places)
    return lambda sets: popcount(sets & mask) >= size-spare


def known_after(turns, windows, path):
    known = set(windows)
    for i in path:
        known = {turns[i][x] for x in known} | set(windows)
    return known


# ---------- puzzles ----------


def cycle(n, *cycles):
    p = list(range(n))
    for c in cycles:
        for a, b in zip(c, c[1:]+c[:1]):
            p[a] = b
    return tuple(p)


def crossing_rings(a, b, gap=1):
    """Ring A has places 0..a-1. Ring B shares place 0, and place gap if gap > 0, with it.
    In B the two shared places are gap apart too. gap = 0 gives one shared place."""
    A = list(range(a))
    rest = list(range(a, a+b-(1 if gap == 0 else 2)))
    if gap == 0:
        B = [0]+rest
    else:
        B = [0]+rest[:gap-1]+[gap]+rest[gap-1:]
    n = a+len(rest)
    return n, [cycle(n, A), cycle(n, B)]


def both_ways(turns):
    return list(turns)+[inverse(t) for t in turns if inverse(t) != t]


AXES = {'R': (0, 1), 'L': (0, -1), 'U': (1, 1), 'D': (1, -1), 'F': (2, 1), 'B': (2, -1)}


def face_turn(axis, side, v):
    """Turn a vector by a quarter about an axis, clockwise when seen from that side."""
    a, b = (axis+1) % 3, (axis+2) % 3
    w = list(v)
    w[a], w[b] = (v[b], -v[a]) if side > 0 else (-v[b], v[a])
    return tuple(w)


def cube(faces, kind):
    """Stickers of the corners or the edges of a cube. Places are grouped by piece.
    Returns the list of places and quarter turns of the named faces."""
    places = []
    for pos in product((1, 0, -1), repeat=3):
        if sum(map(abs, pos)) != (3 if kind == 'corner' else 2):
            continue
        for axis in range(3):
            if pos[axis]:
                normal = tuple(pos[axis] if i == axis else 0 for i in range(3))
                places.append((pos, normal))
    name = {p: i for i, p in enumerate(places)}
    turns = {}
    for f in faces:
        axis, side = AXES[f]
        turns[f] = tuple(
            name[face_turn(axis, side, pos), face_turn(axis, side, nor)]
            if pos[axis] == side else name[pos, nor] for pos, nor in places)
    return places, turns


def all_face_turns(quarter):
    """Quarter and half turns with names."""
    out = {}
    for f, t in quarter.items():
        out[f] = t
        out[f+'2'] = after(t, t)
        out[f+"'"] = inverse(t)
    return out


def spell(places, place):
    pos, nor = places[place]
    letters = {v: k for k, v in AXES.items()}
    first = letters[next((i, x) for i, x in enumerate(nor) if x)]
    rest = ''.join(letters[i, x] for i, x in enumerate(pos) if x and not nor[i])
    return first+rest


# A piece is settled when the seen stickers name the piece and its turning. For a corner two
# stickers are enough, for an edge both are needed. "strong": no two different states agree on the
# known places. "weak": two different states can agree, but only if they differ by an odd
# permutation of the pieces.

def piece_test(pieces, size, strong):
    masks = [np.uint32(((1 << size)-1) << (size*i)) for i in range(pieces)]

    def done(sets):
        unsettled = np.zeros(len(sets), np.int8)
        unseen = np.zeros(len(sets), np.int8)
        for m in masks:
            c = popcount(sets & m)
            unsettled += c < 2
            unseen += c == 0
        ok = unsettled <= 1
        if not strong:
            ok |= (unsettled == 2) & (unseen <= 1)
        return ok
    return done


def two_states(sizes, pieces, flat):
    """Search for two different states that agree on the known stickers.

    pieces: colours of each piece, in clockwise order. sizes: how many stickers are seen at each
    place, always the first ones. Returns the set of signs of the differences that can occur.
    flat is the number of ways to put a piece into its place."""
    k = len(pieces)
    found = set()
    looks = []
    for s in sizes:
        table = {}
        for p in range(k):
            for r in range(flat):
                seen = tuple(pieces[p][(r+j) % flat] for j in range(s))
                table.setdefault(seen, []).append((p, r))
        looks.append(list(table.values()))
    layer = {(0, 0, 0, 0, False)}
    for i in range(k):
        new = set()
        for used, used2, twist, sign, differ in layer:
            for same in looks[i]:
                for (p, r) in same:
                    if used >> p & 1:
                        continue
                    sp = (used >> p).bit_count()
                    for (q, t) in same:
                        if used2 >> q & 1:
                            continue
                        sq = (used2 >> q).bit_count()
                        new.add((used | 1 << p, used2 | 1 << q, (twist+r-t) % flat,
                                 (sign+sp+sq) % 2, differ or (p, r) != (q, t)))
        layer = new
    for _, _, twist, sign, differ in layer:
        if differ and twist == 0:
            found.add(sign)
    return found


# ---------- machines that never block ----------


def slowest(n, looks, gens):
    """Largest number of pushes that a fixed list needs, over all machines with n states,
    the given look of each state and `gens` different pushes that all are permutations.
    Returns (pushes, machine). The list must tell apart all states that are not alike."""
    perms = [p for p in permutations(range(n)) if p != tuple(range(n))]
    best = (-1, None)
    for ms in combinations(perms, gens):
        cls = alike(ms, looks)
        if len(set(cls)) < n:
            continue
        d = fixed_list(ms, looks)
        if d > best[0]:
            best = (d, ms)
    return best


def alike(ms, looks):
    cls = list(looks)
    while True:
        keys = [(cls[s],)+tuple(cls[m[s]] for m in ms) for s in range(len(looks))]
        names = {k: i for i, k in enumerate(sorted(set(keys)))}
        new = [names[k] for k in keys]
        if len(names) == len(set(cls)):
            return new
        cls = new


def fixed_list(ms, looks):
    """Length of a shortest list that tells apart all states that are not alike."""
    cls = alike(ms, looks)
    want = len(set(cls))
    n = len(looks)

    def split(parts):
        out = set()
        for part in parts:
            by = {}
            for s in part:
                by.setdefault(looks[s], set()).add(s)
            out |= {frozenset(x) for x in by.values()}
        return frozenset(out)

    def classes(parts):
        return sum(len({cls[s] for s in p}) for p in parts)

    start = split([frozenset(range(n))])
    layer, seen, d = {start}, {start}, 0
    while True:
        if any(all(len({cls[s] for s in p}) == 1 for p in parts) for parts in layer):
            return d
        new = set()
        for parts in layer:
            for m in ms:
                q = split([frozenset(m[s] for s in p) for p in parts])
                if q not in seen:
                    seen.add(q)
                    new.add(q)
        layer, d = new, d+1


# ---------- reports ----------


def report_small():
    print('ring of n with a window:', [
        len(learn([cycle(n, list(range(n)))], n, [0], all_seen(range(n)))) for n in range(2, 13)])
    print('row of n, neighbours swap, window at the end:', [
        len(learn([cycle(n, [i, i+1]) for i in range(n-1)], n, [0], all_seen(range(n))))
        for n in range(2, 11)])
    print('the same with the window in the middle:', [
        len(learn([cycle(n, [i, i+1]) for i in range(n-1)], n, [n//2], all_seen(range(n))))
        for n in range(2, 11)])


def report_rings():
    print('ring A, ring B, steps between the two shared places (0: one shared place)')
    print('places, number of orders, window, turns until every bead was seen, with one to spare')
    for a, b, gap in ((4, 4, 0), (5, 5, 0), (6, 6, 0), (7, 7, 0), (4, 4, 1), (5, 5, 1), (6, 6, 1),
                      (6, 6, 2), (7, 7, 2), (8, 8, 2), (9, 9, 2)):
        n, turns = crossing_rings(a, b, gap)
        ts = both_ways(turns)
        size = order(turns)
        row = []
        for w in range(n):
            row.append((len(learn(ts, n, [w], all_seen(range(n)))),
                        len(learn(ts, n, [w], all_seen(range(n), 1)))))
        best = min(row)
        print(a, b, gap, 'places', n, 'orders', size, 'best window', row.index(best), best,
              'at the crossing', row[0], 'worst', max(row))


def report_cube2():
    places, quarter = cube('RUF', 'corner')
    free = [i for i, (pos, _) in enumerate(places) if pos != (-1, -1, -1)]
    assert free == list(range(21))
    quarter = {k: t[:21] for k, t in quarter.items()}
    print('states', order(list(quarter.values())), 'orbits', len(orbits(quarter.values(), 21)))
    for label, moves in (('quarter and half turns', all_face_turns(quarter)),
                         ('quarter turns', {k: t for k, t in all_face_turns(quarter).items()
                                            if '2' not in k})):
        names, ts = list(moves), list(moves.values())
        for w in range(21):
            a = learn(ts, 21, [w], piece_test(7, 3, True))
            b = learn(ts, 21, [w], all_seen(range(21)))
            print(label, 'window', spell(places, w), 'state known after', len(a),
                  'all stickers seen after', len(b), ' '.join(names[i] for i in a))


def cube3_parts():
    ce, qe = cube('RLUDFB', 'edge')
    cc, qc = cube('RLUDFB', 'corner')
    return ce, all_face_turns(qe), cc, all_face_turns(qc)


def report_cube3():
    ce, te, cc, tc = cube3_parts()
    faces = 'RLUDFB'
    both = [tuple(te[f])+tuple(24+x for x in tc[f]) for f in faces]
    total, e, c = order(both), order([te[f] for f in faces]), order([tc[f] for f in faces])
    print('states', total, 'seen through an edge window', e, 'left open', total//e)
    print('seen through a corner window', c, 'left open', total//c)
    for strong in (False, True):
        for half in (True, False):
            names = [k for k in te if half or '2' not in k]
            a = learn([te[k] for k in names], 24, [0], piece_test(12, 2, strong))
            b = learn([tc[k] for k in names], 24, [0], piece_test(8, 3, strong))
            print('strong' if strong else 'weak', 'half turns' if half else 'quarter turns only',
                  'edges', len(a), ' '.join(names[i] for i in a),
                  '| corners', len(b), ' '.join(names[i] for i in b))


def shortest_sets(turns, n, windows, done):
    """For every number of turns the known sets that lie on a shortest list."""
    win = np.uint32(sum(1 << w for w in windows))
    tabs = [image_tables(t) for t in turns]
    visited = np.zeros(1 << n, bool)
    visited[win] = True
    layers = [np.array([win], np.uint32)]
    while not done(layers[-1]).any():
        new = []
        for t in tabs:
            img = np.unique(move_sets(t, layers[-1]) | win)
            img = img[~visited[img]]
            visited[img] = True
            new.append(img)
        layers.append(np.concatenate(new))
    layers[-1] = layers[-1][done(layers[-1])]
    mark = visited
    for i in range(len(layers)-2, -1, -1):
        mark[:] = False
        mark[layers[i+1]] = True
        hit = np.zeros(len(layers[i]), bool)
        for t in tabs:
            hit |= mark[move_sets(t, layers[i]) | win]
        layers[i] = layers[i][hit]
    return [np.sort(x) for x in layers]


def report_pair(beam=40000):
    """One edge window and one corner window together. The lower bound is the edge window alone."""
    ce, te, cc, tc = cube3_parts()
    names = list(te)
    weak, strong = piece_test(12, 2, False), piece_test(12, 2, True)
    layers = shortest_sets([te[k] for k in names], 24, [0], weak)
    print('edge window', spell(ce, 0), 'sets on shortest lists', [len(x) for x in layers])
    et = [image_tables(te[k]) for k in names]
    ct = [image_tables(tc[k]) for k in names]
    for w in range(24):
        win = np.uint32(1 << w)
        front = np.array([1 | (1 << w) << 32], np.uint64)
        back = []
        for layer in layers[1:]:
            keys, src = [], []
            E = (front & np.uint64(0xffffffff)).astype(np.uint32)
            C = (front >> np.uint64(32)).astype(np.uint32)
            for i in range(len(names)):
                e = move_sets(et[i], E) | np.uint32(1)
                at = np.minimum(np.searchsorted(layer, e), len(layer)-1)
                ok = np.nonzero(layer[at] == e)[0]
                c = move_sets(ct[i], C[ok]) | win
                keys.append(e[ok].astype(np.uint64) | c.astype(np.uint64) << np.uint64(32))
                src.append(ok*len(names)+i)
            keys, src = np.concatenate(keys), np.concatenate(src)
            keys, first = np.unique(keys, return_index=True)
            src = src[first]
            if len(keys) > beam:
                # Prefer corner sets with many settled places, then with many known stickers.
                C = (keys >> np.uint64(32)).astype(np.uint32)
                score = popcount(C).astype(np.int32)
                for j in range(8):
                    score += 2*np.minimum(popcount(C & np.uint32(7 << 3*j)), 2).astype(np.int32)
                keep = np.argsort(-score, kind='stable')[:beam]
                keys, src = keys[keep], src[keep]
            front = keys
            back.append(src)
        C = (front >> np.uint64(32)).astype(np.uint32)
        E = (front & np.uint64(0xffffffff)).astype(np.uint32)
        good = (strong(E) & piece_test(8, 3, False)(C)) | piece_test(8, 3, True)(C)
        if good.any():
            at, path = int(np.argmax(good)), []
            for src in reversed(back):
                path.append(names[src[at] % len(names)])
                at = src[at]//len(names)
            print('corner window', spell(cc, w), 'state known after', len(path),
                  ' '.join(path[::-1]))
            return
        print('corner window', spell(cc, w), 'nothing found in', len(front))


def cube2_states():
    """Colours on the 21 places for all positions of the small cube with one corner held."""
    places, quarter = cube('RUF', 'corner')
    colour = [spell(places, p)[0] for p in range(21)]
    colour = np.array(['RLUDFB'.index(c) for c in colour], np.uint8)
    # for every place of a piece, all (piece, turning) as three colours in clockwise order
    clock = []
    for i in range(8):
        pos = places[3*i][0]
        clock.append([0, 1, 2] if pos[0]*pos[1]*pos[2] > 0 else [0, 2, 1])
    ring = [[colour[3*p+clock[p][j]] for j in range(3)] for p in range(7)]
    perms = np.array(list(permutations(range(7))), np.uint8)
    twists = np.array([t for t in product(range(3), repeat=7) if sum(t) % 3 == 0], np.uint8)
    out = np.zeros((len(perms)*len(twists), 21), np.uint8)
    R = np.array(ring, np.uint8)
    for i in range(7):
        for j in range(3):
            # twist 0 puts the colour that is first in ring (the axis 0 sticker) first
            table = R[perms[:, i]][:, :]
            idx = (twists[:, i].astype(int)+j) % 3
            out[:, 3*i+clock[i][j]] = table[:, idx].reshape(-1)
    return out


def careful_play(states, turns, window, truth, sees=None):
    """Turns until a player who always makes the turn with the most even split knows the state."""
    sees = np.arange(256) if sees is None else sees
    cand = np.nonzero(sees[states[:, window]] == sees[states[truth, window]])[0]
    back = tuple(range(states.shape[1]))   # back[p]: first place of the sticker now on p
    steps, used = 0, 0
    while len(cand) > 1:
        best = None
        for i, t in enumerate(turns):
            q = back[inverse(t)[window]]
            count = np.bincount(sees[states[cand, q]], minlength=8)
            score = (int(count.max()), i)
            if best is None or score < best[0]:
                best = (score, i, q)
        score, i, q = best
        if score[0] == len(cand):
            # No turn helps at once. Take the shortest list that does.
            todo = [(back, ())]
            seen = {back[window]}
            found = None
            for b, path in todo:
                for k, t in enumerate(turns):
                    b2 = tuple(b[x] for x in inverse(t))
                    q2 = b2[window]
                    col = sees[states[cand, q2]]
                    if (col != col[0]).any():
                        found = path+(k,)
                        break
                    if len(path) < 3:
                        todo.append((b2, path+(k,)))
                if found:
                    break
            for k in found:
                back = tuple(back[x] for x in inverse(turns[k]))
                steps += 1
        else:
            back = tuple(back[x] for x in inverse(turns[i]))
            steps += 1
        q = back[window]
        cand = cand[sees[states[cand, q]] == sees[states[truth, q]]]
    return steps


def report_careful(trials=300):
    from random import Random
    _, quarter = cube('RUF', 'corner')
    ts = list(all_face_turns({k: t[:21] for k, t in quarter.items()}).values())
    S = cube2_states()
    rng = Random(1)
    got = [careful_play(S, ts, 0, rng.randrange(len(S))) for _ in range(trials)]
    print('careful play from', trials, 'random positions:', {k: got.count(k) for k in
          sorted(set(got))}, 'mean', sum(got)/trials)


def farthest(starts, step):
    """Number of positions and the largest distance, by breadth first search."""
    seen, layer, d = set(starts), list(starts), 0
    while True:
        new = []
        for x in layer:
            for y in step(x):
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        if not new:
            return len(seen), d
        layer, d = new, d+1


def powers(t):
    out, p = [], t
    while p != tuple(range(len(t))):
        out.append(p)
        p = after(p, t)
    return out


def disc_list(k, knobs, discs):
    """Shortest list of single steps after which the red mark of every disc is located, when each
    disc has k positions and a peephole that shows the mark in one of them."""
    full = (1 << k)-1
    start = (1,)*discs

    def turn(known, knob, way):
        out = []
        for d, x in enumerate(known):
            if d in knob:
                x = (x << 1 | x >> (k-1)) & full if way > 0 else (x >> 1 | (x & 1) << (k-1))
                x |= 1
            out.append(x)
        return tuple(out)

    layer, seen, d = [start], {start}, 0
    while True:
        if any(all(x.bit_count() >= k-1 for x in y) for y in layer):
            return d
        new = []
        for y in layer:
            for knob in knobs:
                for way in (1, -1):
                    z = turn(y, knob, way)
                    if z not in seen:
                        seen.add(z)
                        new.append(z)
        layer, d = new, d+1


def report_objects():
    for a in (4, 5, 6):
        n, turns = crossing_rings(a, a, 0)
        for name, goal in (('all beads differ', tuple(range(n))),
                           ('two colours and a gold bead', (0,)+(1,)*(a-1)+(2,)*(a-1))):
            if a == 6 and name[0] == 'a':
                continue
            for how, ts in (('single steps', both_ways(turns)),
                            ('turns of any size', [p for t in turns for p in powers(t)])):
                back = [inverse(t) for t in ts]
                size, far = farthest([goal], lambda x: [tuple(x[i] for i in b) for b in back])
                print('rings', a, a, name, how, 'positions', size, 'farthest', far)
    for k in (5, 7):
        knobs = [(0, 1), (1, 2), (0, 2)]

        def step(x):
            for knob in knobs:
                for w in (1, k-1):
                    yield tuple((v+w) % k if d in knob else v for d, v in enumerate(x))
        print('three discs of', k, 'positions', *farthest([(0, 0, 0)], step),
              'marks located after', disc_list(k, knobs, 3))


def report_machines():
    for n in (3, 4, 5):
        for p in range(2, n):
            best = (-1,)
            for looks in product(range(p), repeat=n):
                if len(set(looks)) == p and list(looks) == sorted(looks):
                    for gens in (1, 2):
                        best = max(best, slowest(n, looks, gens)[:1]+(looks, gens))
            print('states', n, 'looks', p, 'slowest', best, 'bound', (n-p)*(n-p+1)//2)


if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'small'
    {'small': report_small, 'rings': report_rings, 'cube2': report_cube2, 'cube3': report_cube3,
     'machines': report_machines, 'pair': report_pair, 'careful': report_careful,
     'objects': report_objects}[what]()

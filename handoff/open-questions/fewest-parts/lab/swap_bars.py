"""Three bars that let the lanes of a tube change their order: see research/bars/swap_bars.md.

build(g, blocks, edges) gives three pair tables and a label for every legal pose.  Needs numpy.
"""
from math import log2
import numpy as np


def reading(g):
    """Residues, digits and levels for tubes of g lanes."""
    r = g//2+1
    digits = (g*g).bit_length()
    return r, digits, [(a, b, i, c) for a in range(r) for b in range(r) for i in range(digits) for c in range(1 << i)]


class Ruler:
    """Positions of one ruler. kind[p] = (type, block), where the types are
    0/1 wire zones, s/t special core and knob, p pad, w back, c core, k knob (several columns), g gap."""
    def __init__(self, g, blocks, knobs):
        self.kind = []
        add = self.kind.append
        for zone in (0, 1):
            for _ in range(4*g+4):
                add((zone, None))
        add(('g', None)); add(('s', None)); add(('t', None))
        for _ in range(4*g+4):
            add(('g', None))
        for b in range(blocks):
            add(('w', b))
            for i in range(5):
                add(('c', b, i))
            for i in range(knobs):
                add(('k', b, i))
            add(('g', None))
        self.kind.pop()                                         # the last gap is not needed
        self.at = {k: p for p, k in enumerate(self.kind) if len(k) == 3}
        self.back = {k[1]: p for p, k in enumerate(self.kind) if k[0] == 'w'}
        self.s, self.t = self.kind.index(('s', None)), self.kind.index(('t', None))
        self.size = len(self.kind)
        self.main = self.t+1
        self.wire = [[zone*(4*g+4)+4*m for m in range(1, g+1)] for zone in (0, 1)]


def build(g, atoms, edges):
    """atoms is a list of lists of at most g state names, edges a set of pairs of states.
    Returns tables A, B, C, the labels and the names of labels: ('s', v), ('x', j), ('y', j) or corridors (end, end, tag)."""
    r, digits, levels = reading(g)
    q, top = len(atoms), len(levels)
    X, Y = Ruler(g, q, digits), Ruler(g, q, 1)
    h = 4*g+5
    size = (X.size, Y.size, top*(2*h+2)-1)
    xl = lambda j: j*(2*h+2)                                    # first place of the layers and of the single levels
    mid, yl, mid2 = (lambda j: xl(j)+h), (lambda j: xl(j)+h+1), (lambda j: xl(j)+2*h+1)

    # the edges and meetings of two tubes, and the digits of their number
    edges = {tuple(e) for e in edges}
    def joined(a, b):
        return (a, b) in edges or (b, a) in edges
    need = {(u, v): [(a, b) for a in atoms[u] for b in atoms[v] if joined(a, b)] for u in range(q) for v in range(q) if u < v}
    for u in range(q):
        need[u, u] = [(a, a) for a in atoms[u]]+[(a, b) for i, a in enumerate(atoms[u]) for b in atoms[u][i+1:] if joined(a, b)]
    bit = lambda u, v, i: u <= v and len(need[u, v]) >> i & 1

    def pair(a, b):
        """Table A."""
        ka, kb = a[0], b[0]
        if ka in (0, 1):
            return kb in ('w', 'c')
        if kb in (0, 1):
            return ka in ('w', 'c')
        if ka == 'k' and kb == 'k':
            return bool(bit(a[1], b[1], a[2]))
        if {ka, kb} in ({'w'}, {'w', 'k'}, {'t', 'k'}, {'t'}, {'k', 'g'}):
            return False
        return True
    A = np.array([[pair(a, b) for b in Y.kind] for a in X.kind], bool)
    B, C = np.zeros((Y.size, size[2]), bool), np.zeros((X.size, size[2]), bool)

    def span(table, ruler, z0, z1, free):
        for p, k in enumerate(ruler.kind):
            if free(k):
                table[p, z0:z1] = True
    for j, (ra, rb, i, _) in enumerate(levels):
        tube = lambda k: k[0] in ('s', 't', 'w', 'c', 'k')
        span(B, Y, xl(j), xl(j)+h, lambda k: True)
        span(C, X, xl(j), xl(j)+h, tube)
        span(C, X, yl(j), yl(j)+h, lambda k: True)
        span(B, Y, yl(j), yl(j)+h, tube)
        C[:, yl(j):yl(j)+h] = True
        span(C, X, mid(j), mid(j)+1, lambda k: k[0] in ('w', 't') or k[0] == 'k' and k[2] == i and k[1] % r == ra)
        span(B, Y, mid(j), mid(j)+1, lambda k: k[0] in ('w', 't') or k[0] == 'k' and k[1] % r == rb)
        if j+1 < top:
            span(C, X, mid2(j), mid2(j)+1, lambda k: k[0] == 'w')
            span(B, Y, mid2(j), mid2(j)+1, lambda k: k[0] == 'w')
            for p in Y.wire[j % 2]:
                B[p, mid(j):xl(j+1)] = True
            for p in X.wire[j % 2]:
                C[p, mid2(j):yl(j+1)] = True
    legal = A[:, :, None] & B[None] & C[:, None]

    names, ids = [None], {}
    def name(x):
        if x not in ids:
            ids[x] = len(names)
            names.append(x)
        return ids[x]
    label = np.zeros(size, np.int32)

    sites = {}                                                  # posts for edges and meetings
    for (u, v), pairs in need.items():
        todo = list(pairs)
        for j, (ra, rb, i, _) in enumerate(levels):
            if u % r == ra and v % r == rb and len(pairs) >> i & 1:
                a, b = todo.pop()
                sites[u, v, j] = a, b
                label[X.at['k', u, i], Y.at['k', v, 0], mid(j)] = name(('s', a)) if a == b else name((('s', a), ('s', b), 'post'))
        assert not todo

    def tooth(j, lanes, hub, holes, length, start, side):
        """Labels of one tube: back to front, along, upwards. holes: {(first, last place): lane}. side 1 top, -1 bottom."""
        box = np.zeros((5, length, h), np.int32)
        on = {}
        level = lambda m, front: 4*m if front else 4*(g+1-m)

        def cross(m, t, up):
            to = on[m][0] = not on[m][0]
            for front in (False, True):
                zz = level(m, front)
                box[4*front, t, zz:h] = m
                if not up:
                    box[4*front, t, zz:h] = 0
                    box[4*front, t, 0:zz+1] = m
            box[:, t, h-1 if up else 0] = m
            box[4*(not to), on[m][1]:t+1, level(m, not to)] = m
            on[m][1] = t
        first = j % 2 == 1
        for m in range(1, g+1):
            on[m] = [first, 0]
        for zone in (0, 1):
            for m in range(1, g+1):
                cross(m, zone*(4*g+4)+4*m, zone == j % 2)
        state = g if (first == (side == 1)) else 0
        # side 1: lanes 1..state are in front. side -1: lanes 1..state are behind.
        t = start
        for (p0, p1), m in sorted(holes.items()):
            goal = m if side == 1 else m-1
            while state != goal:
                move = state+1 if goal > state else state
                cross(move, t, side == 1)
                state += 1 if goal > state else -1
                t += 4
            assert t-4 <= p0-4 and on[m][0]
            z = level(m, True)
            box[4, p0:p1+1, z:h] = m if side == 1 else box[4, p0:p1+1, z:h]
            if side == -1:
                box[4, p0:p1+1, 0:z+1] = m
            t = p1+4
        for m in range(1, g+1):
            box[4*on[m][0], on[m][1]:, level(m, on[m][0])] = m
        near = np.pad(box, 1)
        wide = np.zeros_like(box)
        for a in range(3):
            for b in range(3):
                for c in range(3):
                    wide = np.maximum(wide, near[a:a+5, b:b+length, c:c+h])
        out = np.full(box.shape, name(hub), np.int32)
        for m, v in enumerate(lanes, 1):
            out[wide == m] = name((('s', v), hub, 'skin'))
            out[box == m] = name(('s', v))
        # lanes without a state stay with the hub
        return out

    def put(where, values):
        """Write where the pose is legal."""
        where = tuple(slice(w, w+1) if isinstance(w, (int, np.integer)) else w for w in where)
        part = legal[where]
        view = label[where]
        view[part] = np.broadcast_to(values, part.shape)[part]
    for j in range(top):
        for u in range(q):
            i = levels[j][2]
            holes = {(Y.at['c', v, 4], Y.at['k', v, 0]): atoms[u].index(sites[u, v, j][0])+1 for v in range(q) if (u, v, j) in sites}
            box = tooth(j, atoms[u], ('x', j), holes, Y.size, Y.main+2, 1)
            x, z = X.back[u], slice(xl(j), xl(j)+h)
            put(np.s_[x:x+1, :, z], box[:1])
            put(np.s_[x+1:x+6, :, z], box)
            put(np.s_[x+6:x+6+digits, :, z], box[4][None])
            holes = {(X.at['k', w, i],)*2: atoms[u].index(sites[w, u, j][1])+1 for w in range(q) if (w, u, j) in sites}
            box = tooth(j, atoms[u], ('y', j), holes, X.size, X.main+2, -1)
            y, z = Y.back[u], slice(yl(j), yl(j)+h)
            put(np.s_[:, y:y+1, z], box[0][:, None])
            put(np.s_[:, y+1:y+6, z], box.transpose(1, 0, 2))
            put(np.s_[:, y+6:y+7, z], box[4][:, None])
            for m, v in enumerate(atoms[u]):                    # wires
                if j+1 < top:
                    put(np.s_[x:x+6, Y.wire[j % 2][m], mid(j):xl(j+1)], name(('s', v)))
                    put(np.s_[X.wire[j % 2][m], y:y+6, mid2(j):yl(j+1)], name(('s', v)))
            for m in range(len(atoms[u]), g):                   # empty lanes: no wire is wanted
                raise ValueError('fill the last tube with single states')
            put(np.s_[x, Y.t, mid(j)], name(('x', j)))
            put(np.s_[X.t, y, mid(j)], name(('y', j)))
        put(np.s_[:, Y.s:Y.t+1, yl(j):yl(j)+h], name(('x', j)))
        put(np.s_[X.s:X.t+1, :, xl(j):xl(j)+h], name(('y', j)))
    return A, B, C, legal, label, names


def length(n):
    """Places of the longest bar for n ordinary states, with the best tube width. n is rounded up to full tubes."""
    best = None
    for g in range(1, n+1):
        r, digits, _ = (g//2+1, (g*g).bit_length(), None)
        q = -(-n//g)
        tail = 12*g+15+q*(7+digits)-1
        z = r*r*(2**digits-1)*(8*g+12)-1
        best = min(best or (max(tail, z), g), (max(tail, z), g))
        if z > best[0]:
            break
    return best

"""Exact relative tracks and individual contact fields for research/universal/lane_plate.md.

Rows map 1-based inputs to 1-based outputs. None blocks the move at that input.
Tracks are pairs of 3-vectors. No mesh, disk cache or external solver is used.
"""
from collections import deque
from fractions import Fraction as Q
from itertools import product


def compile_tracks(rows, n=None):
    """One display. Pass the same maximum n to every display on the plate."""
    rows = tuple(tuple(row) for row in rows)
    if not rows or not rows[0]:
        raise ValueError('need commands and slots')
    size = len(rows[0])
    if n is None:
        n = size
    if not isinstance(n, int) or n < size:
        raise ValueError('undersized plate')
    length, pitch = 12*n+4, 12*(n+1)
    tracks = [((0, 0, 4*i), (0, (2*len(rows)-1)*pitch, 4*i))
              for i in range(1, size+1)]
    for a, row in enumerate(rows):
        targets = [j for j in row if j is not None]
        if (len(row) != size or any(type(j) is not int or not 1 <= j <= size for j in targets)
                or len(set(targets)) != len(targets)):
            raise ValueError('each row must be a partial injection')
        y = 2*a*pitch
        for i, j in enumerate(row, 1):
            if j is None:
                continue
            start, end = 4*i, 4*j
            points = [(0, y, start), (2, y, start), (2+4*n, y-start, start),
                      (2+8*n, y-start, end), (length-2, y, end), (length, y, end),
                      (length, y+pitch, end), (0, y+pitch, end)]
            tracks.extend(zip(points, points[1:]))
    return tuple(tracks)


def strokes(tracks):
    """Infer active or bypass edges from the coordinates of a straight-ended track."""
    span = max(p[0] for seg in tracks for p in seg)
    if not span:
        return {}
    links = {}
    for a, b in tracks:
        if a[0] == b[0]:
            continue
        lo, hi = sorted((a, b))
        if lo in links:
            raise ValueError('ambiguous branch')
        links[lo] = hi
    pitch = span+8
    paths = {}
    for root in links:
        if root[0] != 0:
            continue
        end = root
        while end in links:
            end = links[end]
        if (end[0] != span or end[1] != root[1] or end[1] % pitch
                or end[2] % 4 or root[2] % 4):
            raise ValueError('broken strand')
        lane = root[1] // pitch
        paths.setdefault(lane, {})[root[2]//4] = end[2]//4
    return paths


def shortest(displays, start, goal):
    """Search individual strokes, including bounces. States alternate left and right."""
    maps = tuple(strokes(tracks) for tracks in displays)
    if not maps or len(start) != len(maps) or len(goal) != len(maps):
        raise ValueError('one reading per display required')
    lanes = sorted(set.intersection(*(set(m) for m in maps)))
    inverses = [{b: {j: i for i, j in m[b].items()} for b in lanes} for m in maps]
    source = (None, tuple(start))
    queue = deque([(source, ())])
    seen = {source}
    while queue:
        (pair, pos), path = queue.popleft()
        if pair is None and pos == tuple(goal):
            return path
        for b in lanes:
            if pair is not None and b//2 != pair:
                continue
            table = maps if pair is None else inverses
            out = tuple(m[b].get(i) for m, i in zip(table, pos))
            node = (b//2 if pair is None else None, out)
            if None not in out and node not in seen:
                queue.append((node, path+(b,)))
                seen.add(node)
    return None


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def cross(a, b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def inside(segment, c, radius):
    """Does a segment intersect the open cube? Clip its parameter to each slab."""
    a, b = segment
    lo, hi = 0, 1
    for d, shift in zip(sub(b, a), sub(c, a)):
        if not d:
            if abs(shift) >= radius:
                return False
        else:
            u, v = sorted((Q(shift-radius, d), Q(shift+radius, d)))
            lo, hi = max(lo, u), min(hi, v)
    return lo < hi


def field(tracks, d, delta=Q(1, 8)):
    """Return mesh center, direction and rod radius for the nearest field.

    None denotes a discarded mesh center. Points on a track always give None.
    Every point at distance at least delta gives a field that blocks it.
    """
    m = len(tracks)
    if m == 0 or delta <= 0:
        raise ValueError('nonempty track and positive tolerance required')
    delta = Q(delta)
    h = delta/(384*m)
    c = tuple(round(Q(value)/h)*h for value in d)
    planes = []
    for a, b in tracks:
        if inside((a, b), c, delta/2):
            return None
        w = cross(sub(a, c), sub(b, c))
        if not any(w):
            w = cross(sub(a, c), (1, 0, 0))
            if not any(w):
                w = cross(sub(a, c), (0, 1, 0))
        planes.append((w, max(map(abs, w))))
    steps = [Q(2*i, 2*m-1)-1 for i in range(2*m)]
    for u, v in product(steps, repeat=2):
        e = u, v, 1
        if all(abs(dot(w, e))*8*m >= norm for w, norm in planes):
            return c, e, h
    raise AssertionError('finite direction lemma failed')


if __name__ == '__main__':
    cycle = (2, 3, 1)
    pair = [compile_tracks((cycle, (None, None, 3))),
            compile_tracks(((1, 2, 3), cycle))]
    path = shortest(pair, (1, 1), (1, 2))
    print('strokes', path, 'meter', 38*len(path))
    print('blocked field', field(pair[0], (20, 96, 4)))

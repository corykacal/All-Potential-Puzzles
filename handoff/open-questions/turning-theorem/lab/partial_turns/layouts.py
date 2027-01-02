"""The five chosen layouts, and how to run the map program on them.

Flat layouts: center (x, y) and radius, with neighboring centers one unit apart. Ball layouts: axis (x, y, z) and the
half-angle of the cap in degrees. A stored cut (k, j, a) is the image of cut k after turning about j by a degrees, kept
only inside cut j. Angles count counterclockwise, seen from above or from outside the ball.
"""
import collections, json, math, os, subprocess, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))


def at(a, d=1.0): return (d*math.cos(math.radians(a)), d*math.sin(math.radians(a)))


def discs(centers, r): return [(float(x), float(y), r) for x, y in centers]


CAP3 = math.degrees(math.acos(1.5/18**.5))     # 69.3 degrees: the cut lies at height 3/2 along an axis of length root 18
ARMS = (90, 200, 330)           # directions of the three arms. Gaps 110, 130 and 120 degrees.
LAYOUTS = {
    # the smallest one: three caps on a ball, three colors. Every piece is told apart.
    'three_colors': dict(kind='ball', cuts=[(-4, 1, 1, CAP3), (1, -4, 1, CAP3), (1, 1, -4, CAP3)]),
    # a heart on three discs. The two upper discs store one extra cut each, left and right mirrored.
    'heart': dict(kind='flat', cuts=discs([(0, 0), (1, 0), (.5, -3**.5/2)], 0.72), stored=[(1, 0, 60), (0, 1, -60)]),
    # a house on five discs: a square with a triangle on top
    'house': dict(kind='flat', cuts=discs([(0, 1), (1, 1), (.5, 1+3**.5/2), (0, 0), (1, 0)], 0.6422)),
    # a hub with three straight arms. Disc 0 is the hub. Each arm has two leaves of its color.
    'three_arms': dict(kind='flat', cuts=discs([(0, 0)]+[at(a, d) for a in ARMS for d in (1, 2)], 0.75),
                       paint={'01': 1, '12': 1, '03': 2, '34': 2, '05': 3, '56': 3}),
    # four caps on an egg. Every piece is told apart, because the egg is not round.
    'egg': dict(kind='ball', cuts=[(1, 1, 0, 45.), (1, 0, 1, 45.), (0, 1, 1, 45.), (4, -1, -1, 45.)]),
}


def text(kind, cuts, stored=(), glue=(), paint=None, cap=400000, out='-'):
    rows = [f"{kind} {len(cuts)} {len(stored)} {len(glue)} {-1 if paint is None else len(paint)} {cap} {out}"]
    rows += [' '.join(map(repr, c)) for c in cuts]+[' '.join(map(str, c)) for c in stored]
    rows += [' '.join(g) for g in glue]+[f'{a} {b}' for a, b in (paint or {}).items()]
    return '\n'.join(rows)+'\n'


def program():
    src, exe = os.path.join(HERE, 'explore.cpp'), os.path.join(tempfile.gettempdir(), 'partial_turns_explore')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(['g++', '-O2', '-std=c++17', '-o', exe, src], check=True)
    return exe


def run(want_map=False, **layout):
    """Counts as a dict. With want_map=True also the whole map (pieces, poses, states, edges)."""
    layout = {k: v for k, v in layout.items() if k in ('kind', 'cuts', 'stored', 'glue', 'paint', 'cap')}
    f = tempfile.mktemp(suffix='.json') if want_map else '-'
    line = subprocess.run([program()], input=text(out=f, **layout), capture_output=True, text=True, check=True).stdout.strip()
    res = {}
    for w in line.split():
        a, b = w.split('=', 1); res[a] = b if a in ('stops', 'error') else float(b) if '.' in b or 'e' in b else int(b)
    if not want_map: return res
    with open(f) as h: m = json.load(h)
    os.remove(f)
    return res, m


def graph(m):
    A = [dict() for _ in m['states']]
    for a, b, j, t in m['edges']: A[a].setdefault(b, (j, t))
    return A


def distances(A, goals=(0,)):
    d = {g: 0 for g in goals}; q = collections.deque(goals)
    while q:
        u = q.popleft()
        for v in A[u]:
            if v not in d: d[v] = d[u]+1; q.append(v)
    return d


def solution(m, A, d, s):
    """Turns (disc, degrees) from position s to the goal, and the positions passed."""
    out, way = [], [s]
    while d[s]:
        v = min(v for v in A[s] if d[v] == d[s]-1); j, t = A[s][v]; a = m['angles'][t]
        out.append((j, round(a if a <= 180 else a-360, 2))); s = v; way.append(s)
    return out, way

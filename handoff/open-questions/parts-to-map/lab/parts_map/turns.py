"""Turning and sliding together: one exact answer for loose polyhedral parts with real gaps.

    python3 -B turns.py examples/turn_spindle.json            decide and check
    python3 -B turns.py FILE --gap                            exact range of the critical gap (see below)
    python3 -B turns.py FILE --no-check                       skip the exact check

The search runs in turns.cpp with floating point numbers. Everything it finds is checked here
again with whole numbers only:

  solved    a chain of straight pieces in (rotation, shift) space. Every pair of parts is shown to stay
            apart along every piece by the signs of Bernstein coefficients.
  blocked   a tree that cuts the box of all poses into cells, with multipliers that prove cells empty
            and proofs that no cell joined to the start touches another cell, the goal or the border.
            So the tilt limit of the box is proved, not assumed.
  undecided the passage that is still open, with the overlap of the best pose found in it.

Method and proofs: research/universal/certified_turns.md. File format: see `problem` below.
"""
import itertools, json, math, os, subprocess, sys, tempfile, time
from fractions import Fraction as Fr
from math import gcd, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
UNIT = 1024  # one length unit of turns.cpp is this many units of the file, so that whole numbers stay exact


# ---------------------------------------------------------------- shapes, whole numbers only
def sub(a, b): return tuple(x - y for x, y in zip(a, b))
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def mul(s, a): return tuple(s * x for x in a)
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


class Hull:
    """Corners, faces (outward whole normal, offset, corners) and edges of a convex piece."""
    def __init__(self, points, box=False):
        pts = sorted(set(map(tuple, points)))
        faces = {}
        for i, j, k in itertools.combinations(range(len(pts)), 3):
            n = cross(sub(pts[j], pts[i]), sub(pts[k], pts[i]))
            if n == (0, 0, 0): continue
            g = gcd(gcd(n[0], n[1]), n[2]); n = tuple(x // g for x in n)
            if n in faces and faces[n][0] == dot(n, pts[i]): continue
            side = [dot(n, p) - dot(n, pts[i]) for p in pts]
            if max(side) > 0:
                if min(side) < 0: continue
                n = mul(-1, n)
            faces[n] = (dot(n, pts[i]), [q for q, s in enumerate(side) if s == 0])
        assert len(faces) >= 4, "a piece is flat"
        edges = []
        names = list(faces)
        for a, b in itertools.combinations(range(len(names)), 2):
            common = [q for q in faces[names[a]][1] if q in faces[names[b]][1]]
            if len(common) < 2: continue
            d = cross(names[a], names[b]); common.sort(key=lambda q: dot(d, pts[q]))
            edges.append((common[0], common[-1], a, b, dot(names[a], names[b]) >= 0))
        used = sorted({q for e in edges for q in e[:2]}); new = {q: k for k, q in enumerate(used)}
        self.v = [pts[q] for q in used]
        self.f = [(n, faces[n][0]) for n in names]
        self.e = [(new[a], new[b], f, g, blunt) for a, b, f, g, blunt in edges]
        self.nb = [[] for _ in self.v]
        for a, b, *_ in self.e: self.nb[a].append(b); self.nb[b].append(a)
        self.box = all(sorted(map(abs, n)) == [0, 0, 1] for n, _ in self.f)
        assert len(self.v) - len(self.e) + len(self.f) == 2

    def moved(self, by):
        h = Hull.__new__(Hull); h.v = [add(p, by) for p in self.v]; h.f = [(n, c + dot(n, by)) for n, c in self.f]
        h.e, h.nb, h.box = self.e, self.nb, self.box; return h


class Problem:
    """A parts file, see the module text. Extra keys for turning, all optional:

    "turn": {"tilt": {"Bar": [x, y, z]},    largest tilt looked at, as tan(half angle) about each axis; 1 covers everything up to
                                            the face shared with the next chart
             "full": ["Bar"],               this part may turn all the way round (four charts)
             "room": {"Bar": [[lo],[hi]]},  box for the shift of the part
             "stop": {"Bar": ["x", "rz"]},  along these axes (rx, ry, rz: tilts) the border of the room is a stop that the answer assumes, every other border is
                                            watched: reaching it counts as getting out
             "pivot": {"Bar": [x, y, z]},   the point whose shift is meant, default the middle of the part
             }
    "goal": {"in": {"Bar": [[lo],[hi]]}, "tilt": {"Bar": [[lo],[hi]]}, "chart": {"Bar": k}}   any of them, null for no limit
            {"out": ["Bar"]}                the border of the room counts as out
    """
    def __init__(self, data):
        self.data = data; turn = data.get("turn", {}); self.parts = []; self.loose = []
        pieces = []
        for k, p in enumerate(data["parts"]):
            hulls = [Hull([(b[i * 3], b[j * 3 + 1], b[l * 3 + 2]) for i in (0, 1) for j in (0, 1) for l in (0, 1)]) for b in p.get("boxes", [])]
            hulls += [Hull(q) for q in p.get("pieces", [])]
            fixed = p.get("fixed", False); pts = [q for h in hulls for q in h.v]
            mid = tuple((min(q[i] for q in pts) + max(q[i] for q in pts)) // 2 for i in range(3))
            pivot = (0, 0, 0) if fixed else tuple(turn.get("pivot", {}).get(p["name"], mid))
            hulls = [h.moved(mul(-1, pivot)) for h in hulls]
            self.parts.append(dict(name=p["name"], fixed=fixed, pivot=pivot, L=None if fixed else len(self.loose), hulls=hulls))
            if not fixed: self.loose.append(k)
            pieces += [(k, h) for h in hulls]
        self.pieces = pieces; n = len(self.loose); self.D = 6 * n
        self.pairs = [(a, b) if self.parts[pieces[b][0]]["L"] is not None else (b, a) for a, b in itertools.combinations(range(len(pieces)), 2)
                      if pieces[a][0] != pieces[b][0] and not (self.parts[pieces[a][0]]["fixed"] and self.parts[pieces[b][0]]["fixed"])]
        self.charts = []; lo = []; hi = []; self.start = ([], [])
        goal = data.get("goal", {}); glo = []; ghi = []; gch = []; self.exits = []
        for L, k in enumerate(self.loose):
            p = self.parts[k]; name = p["name"]; full = name in turn.get("full", [])
            self.charts.append([0, 1, 2, 3] if full else [0])
            w = [1, 1, 1] if full else [Fr(round(Fr(str(x)) * 2**20), 2**20) for x in turn.get("tilt", {}).get(name, [.1, .1, .1])]
            room = turn.get("room", {}).get(name); assert room, "give a room for " + name
            lo += [-x for x in w] + [Fr(x + c, UNIT) for x, c in zip(room[0], p["pivot"])]
            hi += list(w) + [Fr(x + c, UNIT) for x, c in zip(room[1], p["pivot"])]
            s = data.get("start", {}).get(name, [0, 0, 0]); s = s if isinstance(s, dict) else dict(shift=s)
            q = s.get("quat", [1, 0, 0, 0]); c = max(range(4), key=lambda i: abs(q[i])) if full else 0
            self.start[0].append(c); self.start[1].extend([Fr(float(Fr(str(q[i])) / Fr(str(q[c])))) for i in range(4) if i != c] + [Fr(x + o, UNIT) for x, o in zip(s["shift"], p["pivot"])])
            for i in range(3):
                for side in (0, 1):
                    if not full and "r" + "xyz"[i] not in turn.get("stop", {}).get(name, []): self.exits.append((6 * L + i, side, "tilt"))
                    if "xyz"[i] not in turn.get("stop", {}).get(name, []): self.exits.append((6 * L + 3 + i, side, "room"))
            box = goal.get("in", {}).get(name) or [[None] * 3] * 2; tilt = goal.get("tilt", {}).get(name) or [[None] * 3] * 2
            for side, out, whole in ((0, glo, lo), (1, ghi, hi)):
                pick = max if side == 0 else min
                out += [whole[6*L+i] if tilt[side][i] is None else pick(whole[6*L+i], Fr(round(Fr(str(tilt[side][i])) * 2**24), 2**24)) for i in range(3)]
                out += [whole[6*L+3+i] if box[side][i] is None else pick(whole[6*L+3+i], Fr(box[side][i] + p["pivot"][i], UNIT)) for i in range(3)]
            gch.append([goal["chart"][name]] if name in goal.get("chart", {}) else self.charts[-1])
        self.lo, self.hi = lo, hi
        self.goals = [(list(c), glo, ghi, "goal") for c in itertools.product(*gch)] if "in" in goal or "tilt" in goal or "chart" in goal else []
        for axis, side, kind in self.exits:
            for c in itertools.product(*self.charts):
                a, b = list(lo), list(hi)
                if side: a[axis] = b[axis]
                else: b[axis] = a[axis]
                self.goals.append((list(c), a, b, kind))

    def text(self, seconds, cells, certificate, verbose):
        f = lambda x: repr(float(x)); out = []
        for p in self.parts:
            r = max(math.sqrt(dot(q, q)) for h in p["hulls"] for q in h.v) / UNIT
            out.append(f"part {p['name'].replace(' ', '_')} {int(not p['fixed'])} {f(r)}")
        for k, h in self.pieces:
            out.append(f"piece {k} {len(h.v)} {len(h.f)} {len(h.e)} {int(h.box)}")
            out += [" ".join(f(Fr(x, UNIT)) for x in q) for q in h.v]
            for n, c in h.f:
                l = math.sqrt(dot(n, n)); out.append(" ".join(f(x / l) for x in n) + f" {f(c / l / UNIT)} {f(l)}")
            out += [f"{a} {b} {x} {y} {int(blunt)}" for a, b, x, y, blunt in h.e]
        out += [f"pair {a} {b}" for a, b in self.pairs]
        out.append("start " + " ".join(map(str, self.start[0])) + " " + " ".join(f(x) for x in self.start[1]))
        out.append("charts " + " ".join(f"{len(c)} " + " ".join(map(str, c)) for c in self.charts))
        out.append("domain " + " ".join(f"{f(a)} {f(b)}" for a, b in zip(self.lo, self.hi)))
        for c, a, b, _ in self.goals: out.append("goal " + " ".join(map(str, c)) + " " + " ".join(f"{f(x)} {f(y)}" for x, y in zip(a, b)))
        out += [f"time {seconds}", f"nodes {cells}", f"certificate {int(certificate)}", f"verbose {int(verbose)}"]
        return "\n".join(out) + "\n"


def engine(loose):
    exe = os.path.join(tempfile.gettempdir(), f"parts_map_turns_{os.getuid() if hasattr(os, 'getuid') else 0}_{loose}"); src = os.path.join(HERE, "turns.cpp")
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(["g++", "-O2", "-march=native", "-std=c++17", f"-DLOOSE={loose}", "-o", exe, src], check=True)
    return exe


def decide(problem, seconds=60, cells=200000, certificate=True, verbose=False):
    with tempfile.TemporaryDirectory() as d:
        a, b = os.path.join(d, "in"), os.path.join(d, "out.json")
        with open(a, "w") as f: f.write(problem.text(seconds, cells, certificate, verbose))
        subprocess.run([engine(len(problem.loose)), a, b], check=True)
        with open(b) as f: return json.load(f)


# ---------------------------------------------------------------- exact polynomials: {packed exponents: whole number}
def pmul(a, b):
    r = {}
    for i, x in a.items():
        for j, y in b.items(): r[i + j] = r.get(i + j, 0) + x * y
    return r
def padd(a, b, s=1):
    r = dict(a)
    for i, x in b.items(): r[i] = r.get(i, 0) + s * x
    return r
def pscale(a, s): return {i: s * x for i, x in a.items()} if s else {}
def psum(terms):
    r = {}
    for s, a in terms:
        if s:
            for i, x in a.items(): r[i] = r.get(i, 0) + s * x
    return r
ONE = {0: 1}


class Frame:
    """Poses whose quaternions and shifts are polynomials: rotation matrices times |q|^2, and |q|^2."""
    def __init__(self, problem, quats, shifts, scale):
        # quats[L]: four polynomials; shifts[L]: three polynomials in file units times scale
        self.pr, self.scale, self.M, self.S, self.t = problem, scale, [], [], []
        for k, p in enumerate(problem.parts):
            if p["fixed"]:
                self.M.append([[ONE if i == j else {} for j in range(3)] for i in range(3)]); self.S.append(ONE); self.t.append([{}, {}, {}]); continue
            a, b, c, d = quats[p["L"]]; s = {}
            for x, y in itertools.combinations_with_replacement(range(4), 2): s[x, y] = pmul(quats[p["L"]][x], quats[p["L"]][y])
            diag = lambda *e: psum([(e[i], s[i, i]) for i in range(4)]); two = lambda x, y, g, z, w: psum([(2, s[x, y]), (2 * g, s[z, w])])
            self.M.append([[diag(1, 1, -1, -1), two(1, 2, -1, 0, 3), two(1, 3, 1, 0, 2)],
                           [two(1, 2, 1, 0, 3), diag(1, -1, 1, -1), two(2, 3, -1, 0, 1)],
                           [two(1, 3, -1, 0, 2), two(2, 3, 1, 0, 1), diag(1, -1, -1, 1)]])
            self.S.append(diag(1, 1, 1, 1)); self.t.append(shifts[p["L"]])
        self.memo = {}

    def turn(self, k, v):
        key = (k, v)
        if key not in self.memo: self.memo[key] = [psum([(v[j], self.M[k][i][j]) for j in range(3)]) for i in range(3)]
        return self.memo[key]

    def between(self, i, j):
        key = ("t", i, j)
        if key not in self.memo: self.memo[key] = [padd(self.t[j][c], self.t[i][c], -1) for c in range(3)]
        return self.memo[key]

    @staticmethod
    def inner(a, b): return psum([(1, pmul(x, y)) for x, y in zip(a, b)])

    def face(self, i, n, c, j, v):
        """(n in the frame of part i).(point v of part j) - c, times |q_i|^2 |q_j|^2 and the scale."""
        N = self.turn(i, n); scale = self.scale
        return psum([(scale, self.inner(N, self.turn(j, v))), (1, pmul(self.inner(N, self.between(i, j)), self.S[j])), (-c * scale, pmul(self.S[i], self.S[j]))])

    def row(self, feat, kind, v, K=None):
        """A row of a separating feature. It is >= 0 when the feature separates."""
        pair, t, x, y, s = feat; ia, ib = self.pr.pairs[pair]; (i, A), (j, B) = self.pr.pieces[ia], self.pr.pieces[ib]
        if t == 0: n, c = A.f[x]; return self.face(i, n, c, j, B.v[v])
        if t == 1: n, c = B.f[x]; return self.face(j, n, c, i, A.v[v])
        a, a2, f1, f2, _ = A.e[x]; b, b2, _, _, _ = B.e[y]; e, f = sub(A.v[a2], A.v[a]), sub(B.v[b2], B.v[b])
        E, F = self.turn(i, e), self.turn(j, f)
        if kind == 0:
            n = [padd(pmul(E[1], F[2]), pmul(E[2], F[1]), -1), padd(pmul(E[2], F[0]), pmul(E[0], F[2]), -1), padd(pmul(E[0], F[1]), pmul(E[1], F[0]), -1)]
            # n.(Q_j b + t_j - Q_i a - t_i); n.(Q_j b) = E.(F x Q_j b) = |q_j|^2 E.Q_j(f x b) and so on
            return psum([(s, self.inner(n, self.between(i, j))), (s * self.scale, self.inner(E, self.turn(j, cross(f, B.v[b])))), (s * self.scale, self.inner(self.turn(i, cross(e, A.v[a])), F))])
        if kind == 1: assert v in A.nb[a]; return pscale(self.inner(self.turn(i, cross(sub(A.v[a], A.v[v]), e)), F), s)
        if kind == 2: assert v in B.nb[b]; return pscale(self.inner(E, self.turn(j, cross(f, sub(B.v[v], B.v[b])))), s)
        n, c = A.f[(f1, f2)[(kind - 3) % 2]]                     # cut: |n.(middle of f) - c| <= K, K in file units for a unit normal
        twice = self.face(i, mul(1, n), 2 * c, j, add(B.v[b], B.v[b2]))
        # face() with the doubled corner counts the shift once, so add it again
        twice = padd(twice, pmul(self.inner(self.turn(i, n), self.between(i, j)), self.S[j]))
        size = 2 * K * up(dot(n, n)); wall = pmul(self.S[i], self.S[j])
        return psum([(size.denominator * (1 if kind < 5 else -1), twice), (size.numerator * self.scale, wall)])


def up(square, bits=40):
    """A fraction just above the root of a whole number."""
    r = isqrt(square)
    return Fr(r) if r * r == square else Fr(isqrt(square << (2 * bits)) + 1, 1 << bits)


def most(p):
    """Upper bound of a polynomial for all variables in [-1, 1]."""
    return sum(c if k == 0 else (max(c, 0) if even(k) else abs(c)) for k, c in p.items())
def even(k): return not k & 0o1111111111111111111111111
def least(p): return -most(pscale(p, -1))


class Checker:
    def __init__(self, problem): self.pr = problem; self.proofs = 0; self.frames = {}

    def frame(self, cell):
        ch, lo, hi = cell; key = (tuple(ch), tuple(lo), tuple(hi))
        if key in self.frames: return self.frames[key]
        quats, shifts = [], []; dq, dt = 1, 1
        for k, x in enumerate(itertools.chain(lo, hi)):
            d = x.denominator
            if k % self.pr.D % 6 < 3: dq = max(dq, d)
            else: dt = max(dt, d)
        dq *= 2; dt *= 2                                       # all denominators are powers of two
        for L in range(len(self.pr.loose)):
            q = [None] * 4; q[ch[L]] = {0: dq}
            for r in range(3):
                k = 6 * L + r; q[r if r < ch[L] else r + 1] = self.linear(lo[k], hi[k], k, dq)
            quats.append(q); shifts.append([self.linear(lo[6*L+3+r] * UNIT, hi[6*L+3+r] * UNIT, 6*L+3+r, dt) for r in range(3)])
        if len(self.frames) > 50: self.frames.clear()
        fr = self.frames[key] = Frame(self.pr, quats, shifts, dt); return fr

    @staticmethod
    def linear(a, b, k, den):
        m, h = (a + b) / 2 * den, (b - a) / 2 * den; assert m.denominator == h.denominator == 1 and h >= 0
        return {0: int(m), 1 << (3 * k): int(h)} if h else {0: int(m)}

    def cut_ok(self, fr, feat, K):
        """K (file units) bounds how far apart two nearly parallel edges can be when only they separate."""
        key = ("cut", feat, K)
        if key in fr.memo: return fr.memo[key]
        pair, _, x, y, _ = feat; ia, ib = self.pr.pairs[pair]; (i, A), (j, B) = self.pr.pieces[ia], self.pr.pieces[ib]
        a, a2, *_, ba = A.e[x]; b, b2, *_, bb = B.e[y]; e, f = sub(A.v[a2], A.v[a]), sub(B.v[b2], B.v[b]); ok = ba or bb
        wall = pmul(fr.S[i], fr.S[j]); low = least(wall); ok = ok and low > 0; val = fr.inner(fr.turn(i, e), fr.turn(j, f)); size = up(dot(e, e) * dot(f, f))
        if most(val) < 0: val = pscale(val, -1)
        ok = ok and least(val) > 0
        if ok:
            chord2 = Fr(2 * most(psum([(size.numerator, wall), (-size.denominator, val)])), size.numerator * low)
            mid = tuple(Fr(p + q, 2) for p, q in zip(B.v[b], B.v[b2])); rb2 = max(dot(sub(v, mid), sub(v, mid)) for v in B.v); rb = up_fr(rb2); far2 = 0
            for c in range(3):
                n = tuple(int(c == k) for k in range(3)); z = [2 * m for m in mid]
                p = psum([(fr.scale, fr.inner(fr.turn(i, n), fr.turn(j, tuple(int(q) for q in z)))), (2, pmul(fr.inner(fr.turn(i, n), fr.between(i, j)), fr.S[j]))])
                h, l, big = most(p), least(p), most(wall); h = Fr(h, 2 * fr.scale * (low if h > 0 else big)); l = Fr(l, 2 * fr.scale * (low if l < 0 else big))
                lo, hi = min(v[c] for v in A.v), max(v[c] for v in A.v); d = max(h - lo, hi - l)
                if A.box: d = min(d, rb + hi - lo)
                far2 += d * d
            ok = K * K >= 2 * chord2 * max(rb2, far2)
        fr.memo[key] = ok; return ok

    def empty(self, cell, label, proof, extra=None):
        """No legal pose of the cell is separated by all features of the label (and has extra >= 0)."""
        if proof is None: raise ValueError("a proof is missing")
        if isinstance(proof, dict):
            k, at = proof["axis"], Fr(proof["at"]); ch, lo, hi = cell; assert lo[k] <= at <= hi[k]
            self.empty((ch, lo, hi[:k] + [at] + hi[k+1:]), label, proof["lo"], extra); self.empty((ch, lo[:k] + [at] + lo[k+1:], hi), label, proof["hi"], extra); return
        fr = self.frame(cell); top = max(y for *_, y in proof); total = {}
        for f, kind, v, K, y in proof:
            assert y >= 0
            if f < 0: p = extra(fr)
            else:
                K = Fr(K) * UNIT
                if kind >= 3 and not self.cut_ok(fr, tuple(label[f]), K): raise ValueError("a cut is not justified")
                p = fr.row(label[f], kind, v, K)
            total = psum([(1, total), (int(Fr(y) / Fr(top) * 2**44) if f >= 0 or len(proof) > 1 else 1, p)])
        self.proofs += 1
        if most(total) >= 0: raise ValueError("a cell is not proved empty")

    def features(self, pair, side=None, faces=None):
        ia, ib = self.pr.pairs[pair]; A, B = self.pr.pieces[ia][1], self.pr.pieces[ib][1]; signs = (-1, 1)
        if side is None:
            return [(pair, 0, k, 0, 0) for k in range(len(A.f))] + [(pair, 1, k, 0, 0) for k in range(len(B.f))] + [(pair, 2, a, b, s) for a in range(len(A.e)) for b in range(len(B.e)) for s in signs]
        Q, O = (B, A) if side else (A, B); need = [(pair, side, f, 0, 0) for f in faces]
        if len(faces) == 2:
            n, m = Q.f[faces[0]][0], Q.f[faces[1]][0]; edge = [k for k, e in enumerate(Q.e) if {e[2], e[3]} == set(faces)]
            if edge: need += [(pair, 2, k, edge[0], s) if side else (pair, 2, edge[0], k, s) for k in range(len(O.e)) for s in signs]
            else: assert n == mul(-1, m), "the reduction needs parallel or neighbouring faces"
        else: assert len(faces) < 2
        return need

    def tree(self, t, cell, label):
        """Walks a tree and collects its leaves."""
        ch, lo, hi = cell
        if "empty" in t: self.empty(cell, label, t["empty"]); return
        for k, side, at, proof in t.get("cut", []):
            at = Fr(at); assert lo[k] <= at <= hi[k]
            if side: self.empty((ch, lo[:k] + [at] + lo[k+1:], hi), label, proof); hi = hi[:k] + [at] + hi[k+1:]
            else: self.empty((ch, lo, hi[:k] + [at] + hi[k+1:]), label, proof); lo = lo[:k] + [at] + lo[k+1:]
        cell = (ch, lo, hi)
        if "axis" in t:
            k, at = t["axis"], Fr(t["at"]); assert lo[k] <= at <= hi[k]
            self.tree(t["kids"][0], (ch, lo, hi[:k] + [at] + hi[k+1:]), label); self.tree(t["kids"][1], (ch, lo[:k] + [at] + lo[k+1:], hi), label)
        elif "pair" in t:
            pair = t["pair"]; side = t.get("side"); faces = t.get("faces"); need = self.features(pair, side, faces)
            if side is not None:                                # the other faces are never crossed by the other piece
                ia, ib = self.pr.pairs[pair]; (i, A), (j, B) = self.pr.pieces[ia], self.pr.pieces[ib]
                if side: (i, A), (j, B) = (j, B), (i, A)
                todo = {(f, v) for f in range(len(A.f)) if f not in faces for v in range(len(B.v))}
                for f, v, proof in t["within"]:
                    n, c = A.f[f]; self.empty(cell, label, proof, lambda fr: fr.face(i, n, c, j, B.v[v])); todo.discard((f, v))
                assert not todo
            kids = {tuple(f): k for f, k in t["kids"]}; assert set(need) <= set(kids), "a way to be apart is missing"
            for f, k in kids.items(): self.tree(k, cell, label + [f])
        else: self.leaves[t["id"]] = (cell, label, t["in"])

    def meet(self, a, b):
        """Common part of two cells, in the charts of a."""
        out = [(list(a[0]), list(a[1]), list(a[2]))]
        for L in range(len(self.pr.loose)):
            new = []
            for ch, lo, hi in out:
                for k in range(6*L+3, 6*L+6): lo[k] = max(lo[k], b[1][k]); hi[k] = min(hi[k], b[2][k])
                ka, kb = a[0][L], b[0][L]
                if ka == kb:
                    for k in range(6*L, 6*L+3): lo[k] = max(lo[k], b[1][k]); hi[k] = min(hi[k], b[2][k])
                    new.append((ch, lo, hi)); continue
                place = lambda c, q: 6 * L + (q if q < c else q - 1)
                for s in (-1, 1):
                    l, h = list(lo), list(hi); ok = a[1][place(ka, kb)] <= s <= a[2][place(ka, kb)] and b[1][place(kb, ka)] <= s <= b[2][place(kb, ka)]
                    if not ok: continue
                    l[place(ka, kb)] = h[place(ka, kb)] = Fr(s)
                    for q in range(4):
                        if q in (ka, kb): continue
                        u, v = b[1][place(kb, q)], b[2][place(kb, q)]
                        if s < 0: u, v = -v, -u
                        l[place(ka, q)] = max(l[place(ka, q)], u); h[place(ka, q)] = min(h[place(ka, q)], v)
                    new.append((list(ch), l, h))
            out = new
        return [c for c in out if all(x <= y for x, y in zip(c[1], c[2]))]

    def blocked(self, cert):
        pr = self.pr; self.leaves = {}; exact = lambda c: (list(c[0]), [Fr(x) for x in c[1]], [Fr(x) for x in c[2]])
        want = {tuple(c) for c in itertools.product(*pr.charts)}; seen = set()
        for root, t in cert["trees"]:
            root = exact(root); assert root[1] == [Fr(x) for x in pr.lo] and root[2] == [Fr(x) for x in pr.hi]; seen.add(tuple(root[0])); self.tree(t, root, [])
        assert seen == want
        goals = [(list(c), [Fr(x) for x in a], [Fr(x) for x in b]) for c, a, b, _ in pr.goals]
        apart = {}
        for a, b, c, proof in cert["apart"]: apart.setdefault((a, b), []).append((exact(c), proof))
        inner = [(k, v) for k, v in self.leaves.items() if v[2]]; outer = [(k, v) for k, v in self.leaves.items() if not v[2]]
        outer += [(-1 - g, (c, [], 0)) for g, c in enumerate(goals)]
        for a, (ca, la, _) in inner:
            for b, (cb, lb, _) in outer:
                if ca[0] == cb[0] and any(ca[1][k] > cb[2][k] or cb[1][k] > ca[2][k] for k in range(pr.D)): continue
                for c in self.meet(ca, cb):
                    proof = [p for q, p in apart.get((a, b), []) if q == c]
                    if not proof: raise ValueError("two cells are not proved apart")
                    self.empty(c, la + lb, proof[0])
        # the start lies in a cell of the inner side, separated as its label says
        point = (pr.start[0], pr.start[1], pr.start[1]); fr = self.frame(point)
        for _, (c, l, _) in inner:
            if c[0] == point[0] and all(x <= y <= z for x, y, z in zip(c[1], point[1], c[2])) and all(self.at(fr, f) for f in l): break
        else: raise ValueError("the start is in no cell")
        return dict(proofs=self.proofs, leaves=len(self.leaves), joined=len(inner))

    def rows(self, f):
        pair, t, x, y, _ = f; ia, ib = self.pr.pairs[pair]; A, B = self.pr.pieces[ia][1], self.pr.pieces[ib][1]
        if t < 2: return [(0, v) for v in range(len((A if t else B).v))]
        a, a2, *_ = A.e[x]; b, b2, *_ = B.e[y]
        return [(0, 0)] + [(1, v) for v in A.nb[a] if v != a2] + [(2, v) for v in B.nb[b] if v != b2]
    def at(self, fr, f): return all(fr.row(f, k, v).get(0, 0) >= 0 for k, v in self.rows(f))

    # ---------------------------------------------------------- motions
    def path(self, path):
        pr = self.pr; pts = [(list(c), [Fr(x) for x in z]) for c, z in path]
        assert pts[0] == (list(pr.start[0]), list(pr.start[1])), "the path starts elsewhere"
        for (ca, a), (cb, b) in zip(pts, pts[1:]):
            if ca != cb: assert self.same(ca, a, cb, b), "a jump between charts"
            elif a != b: self.segment(ca, a, b)
        end = pts[-1]; assert any(c == end[0] and all(x <= y <= z for x, y, z in zip(l, end[1], h)) for c, l, h, _ in pr.goals), "the path ends elsewhere"
        return dict(pieces=len(pts) - 1, signs=self.proofs)
    def quat(self, c, z, L): q = list(z[6*L:6*L+3]); q.insert(c[L], Fr(1)); return q
    def same(self, ca, a, cb, b):
        for L in range(len(pr := self.pr.loose)):
            p, q = self.quat(ca, a, L), self.quat(cb, b, L)
            if any(p[i] * q[j] != p[j] * q[i] for i in range(4) for j in range(4)) or a[6*L+3:6*L+6] != b[6*L+3:6*L+6]: return False
        return True
    def segment(self, ch, a, b):
        """Every pair of pieces stays apart on the straight piece from a to b."""
        todo = [(Fr(0), Fr(1), list(range(len(self.pr.pairs))), 0)]
        while todo:
            s0, s1, pairs, depth = todo.pop(); z0 = [x + s0 * (y - x) for x, y in zip(a, b)]; z1 = [x + s1 * (y - x) for x, y in zip(a, b)]; quats, shifts = [], []
            dq = dt = 1
            for k, x in enumerate(z0 + z1):
                if k % self.pr.D % 6 < 3: dq = max(dq, x.denominator)
                else: dt = max(dt, (x * UNIT).denominator)
            line = lambda x, y, d: {0: int(x * d), 1: int((y - x) * d)}
            for L in range(len(ch)):
                q = [line(z0[6*L+r], z1[6*L+r], dq) for r in range(3)]; q.insert(ch[L], {0: dq}); quats.append(q)
                shifts.append([line(z0[6*L+3+r] * UNIT, z1[6*L+3+r] * UNIT, dt) for r in range(3)])
            fr = Frame(self.pr, quats, shifts, dt); bad = []
            for p in pairs:
                for f in self.best(ch, [(float(x) + float(y)) / 2 for x, y in zip(z0, z1)], p):
                    if all(bernstein(fr.row(f, k, v)) for k, v in self.rows(f)): self.proofs += 1; break
                else: bad.append(p)
            if bad:
                if depth > 22: raise ValueError(f"pieces {[self.pr.pairs[p] for p in bad]} are not proved apart at {[float(x) for x in z0]}")
                m = (s0 + s1) / 2; todo += [(s0, m, bad, depth + 1), (m, s1, bad, depth + 1)]
    def best(self, ch, z, pair, count=4):
        """Likely separating features at a pose, best first. Floating point, only a guess."""
        ia, ib = self.pr.pairs[pair]; (i, A), (j, B) = self.pr.pieces[ia], self.pr.pieces[ib]; pose = {}
        for k in (i, j):
            L = self.pr.parts[k]["L"]
            if L is None: pose[k] = (((1, 0, 0), (0, 1, 0), (0, 0, 1)), (0, 0, 0)); continue
            q = list(z[6*L:6*L+3]); q.insert(ch[L], 1.0); s = sum(x * x for x in q); a, b, c, d = q
            pose[k] = (((( a*a+b*b-c*c-d*d)/s, 2*(b*c-a*d)/s, 2*(b*d+a*c)/s), (2*(b*c+a*d)/s, (a*a-b*b+c*c-d*d)/s, 2*(c*d-a*b)/s), (2*(b*d-a*c)/s, 2*(c*d+a*b)/s, (a*a-b*b-c*c+d*d)/s)), [x * UNIT for x in z[6*L+3:6*L+6]])
        rot = lambda k, v: tuple(dot(r, v) for r in pose[k][0]); put = lambda k, v: add(rot(k, v), pose[k][1])
        va, vb = [put(i, v) for v in A.v], [put(j, v) for v in B.v]; out = []
        for t, P, k, other in ((0, A, i, vb), (1, B, j, va)):
            for x, (n, c) in enumerate(P.f):
                n, l = rot(k, n), math.sqrt(dot(n, n)); out.append(((min(dot(n, v) for v in other) - c - dot(n, pose[k][1])) / l, (pair, t, x, 0, 0)))
        out.sort(reverse=True)
        if out[0][0] > 1: return [f for _, f in out[:count]]
        dirs = {}
        for x, (a, a2, *_) in enumerate(A.e):
            for y, (b, b2, *_) in enumerate(B.e):
                n = cross(sub(va[a2], va[a]), sub(vb[b2], vb[b])); l = math.sqrt(dot(n, n))
                if l < 1e-6: continue
                for s in (-1, 1):
                    m = mul(s / l, n); gap = dot(m, vb[b]) - dot(m, va[a]); slip = max(max(dot(m, v) for v in va) - dot(m, va[a]), dot(m, vb[b]) - min(dot(m, v) for v in vb))
                    if slip < 1e-3: out.append((gap, (pair, 2, x, y, s)))
        out.sort(reverse=True); return [f for _, f in out[:count]]


def up_fr(x, bits=40): return Fr(isqrt(int(x * (1 << (2 * bits)))) + 1, 1 << bits)


def bernstein(p):
    """p(s) >= 0 for 0 <= s <= 1, by the signs of its Bernstein coefficients."""
    d = max(p, default=0); c = [p.get(k, 0) for k in range(d + 1)]
    return all(sum(Fr(math.comb(k, i), math.comb(d, i)) * c[i] for i in range(k + 1)) >= 0 for k in range(d + 1))


def solve(data, seconds=60, cells=200000, check=True, verbose=False):
    """Decides one parts file. The answer carries what the exact check has confirmed."""
    pr = data if isinstance(data, Problem) else Problem(data); r = decide(pr, seconds, cells, check, verbose); t = time.time()
    if r["status"] == "solved":
        end = r["path"][-1]; z = [Fr(x) for x in end[1]]
        r["reached"] = next((k for c, l, h, k in pr.goals if c == end[0] and all(x <= y <= w for x, y, w in zip(l, z, h))), None)
    if check and r["status"] in ("solved", "blocked"):
        c = Checker(pr); r["checked"] = c.path(r["path"]) if r["status"] == "solved" else c.blocked(r["certificate"]); r["checked"]["seconds"] = round(time.time() - t, 2)
    return r


def short(r):
    s = {k: v for k, v in r.items() if k not in ("path", "certificate")}
    if "path" in r: s["pieces"] = len(r["path"]) - 1
    return s


if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if not x.startswith("-")]
    for name in a:
        with open(name) as f: data = json.load(f)
        print(os.path.basename(name), json.dumps(short(solve(data, check="--no-check" not in sys.argv, verbose="-v" in sys.argv))))

"""Rational stress tests of the two-clearance comparison in stable_audit.md."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, pairwise, product
import unittest

if __package__:
    from .axis_births import build as births
    from .axis_graph import build
    from .incidence_limits import static, stabilize
    from .loop_space import presentation
    from .merger_slots import network
    from .test_stable_diagrams import Stable, graded, square
else:
    from axis_births import build as births
    from axis_graph import build
    from incidence_limits import static, stabilize
    from loop_space import presentation
    from merger_slots import network
    from test_stable_diagrams import Stable, graded, square


@dataclass(frozen=True)
class Window:
    k: F
    e: F
    t: F
    rho: F
    tip: F
    d: F = F(1, 4)


def window(board, margin, peak=1, full_trim=False):
    """Take alpha=beta=rho/4. The error bound does not depend on the grade."""
    if not 0 < margin <= F(1, 2):
        raise ValueError('Use a common margin in (0,1/2]')
    n, m, s, d = board.n, board.m, board.last, F(1, 4)
    k = min(margin, F(1, 2*peak))/8
    rate = 4*n*peak
    tip = rate+(s+2)*d
    e = min(F(1, rate), k/(2*n*board.height*(rate+1)))/2
    t = F(1) if full_trim else k/(4*(s+2))
    slope = tip+(s+2)*d+rate*(1+(m+1)*d)
    rho = min(F(1, 32*n*peak), k/(8*n*tip), t/(2*d), e*t/(2*slope))/2
    return Window(k, e, t, rho, tip)


def trim(path, t):
    path = path.copy()
    for i, j in ((0, 1), (-1, -2)):
        path[i] = tuple(a+t*(b-a) for a, b in zip(path[i], path[j]))
    return path


def peak_coordinates(board, w, path):
    """Piecewise linear path. Clip each segment to each visited stage in z."""
    peaks = [F(0)]*board.n
    h = board.height
    for (x, _, z), (u, _, v) in pairwise(path):
        if v < z:
            x, z, u, v = u, v, x, z
        for i in range(max(0, z//h-1), min(board.n, v//h+1)):
            a, b = max(z, i*h), min(v, (i+1)*h)
            if a <= b:
                peak = max(x, u) if z == v else x+(u-x)*F((b if u >= x else a)-z, v-z)
                peaks[i] = max(peaks[i], peak-w.rho)
    return tuple((board.m-w.e-w.rho-x)/(1-2*w.e) for x in peaks)


def accepts(board, cap, face):
    return all(base+2*sum(row[i] for i in face) <= high
               for base, row, high in zip(board.offsets, board.rows, cap[1:], strict=True))


def cutoff(board, cap, v):
    total = list(board.offsets)
    for i in sorted(range(board.n), key=v.__getitem__, reverse=True):
        if v[i] <= 0:
            break
        for j, row in enumerate(board.rows):
            total[j] += 2*row[i]
            if total[j] > cap[j+1]:
                return v[i]
    return F(0)


def normalize(v, threshold):
    values = tuple(max(F(0), x-threshold) for x in v)
    mass = sum(values)
    if not mass:
        raise ValueError('No survivor')
    return tuple(x/mass for x in values)


def supports(n):
    return (face for k in range(1, n+1) for face in combinations(range(n), k))


class Audit(unittest.TestCase):
    def test_margin_programs(self):
        # Challenge every nonempty subset, including all higher dimensional failures.
        stable, caps, _ = graded(square())
        graph, times, _, gap = build(2, [(0, 0, 0), (1, 0, 3), (0, 1, 3)])
        net = network(2, [(0, 1, (1, 0)), (1, 0, (0, 1))],
                      product(range(2), repeat=2))
        solid, cost, _ = static([(0, 1), (1, 2)])
        inc, levels, gaps = stabilize(solid, {(): cost})
        for board, budgets, margin in ((stable, caps, F(1, 4)), (graph, times, gap),
                                       (net.model, net.caps, F(1, net.scale)),
                                       (inc, levels, min(gaps))):
            w = window(board, margin)
            radius = 4*w.k+8*board.n*w.rho*w.tip
            self.assertLess(radius, margin)
            self.assertLess(F(1, 4)+board.n*w.rho, F(1, 2)-2*w.k)
            for grade, cap in budgets.items():
                faces = set()
                for face in supports(board.n):
                    slack = min(b-z-2*sum(row[i] for i in face)
                                for b, z, row in zip(cap[1:], board.offsets, board.rows))
                    self.assertGreaterEqual(abs(slack), margin)
                    if slack > 0:
                        faces.add(face)
                if board is net.model:
                    self.assertEqual(faces, {(i,) for i in range(board.n)} | net.target(grade))
                elif board is graph:
                    # Two permanent paths, three initial leaves, then one or three switches.
                    self.assertEqual(sum(len(f) == 2 for f in faces), 8 if grade == 0 else 10)
                    self.assertLessEqual(max(map(len, faces)), 2)

    def test_trimmed_witnesses(self):
        board = Stable([(1, 1, 1), (0, F(1, 2), 1)])
        cap = board.caps(F(1, 2), [F(9, 4), F(7, 4)])
        w = window(board, F(1, 2))
        tiny = w.e/10
        for u in ((1, 0, 0), (0, 1-tiny, tiny), (F(1, 2), 0, F(1, 2))):
            full = board.canonical(u, w.e)
            path = trim(full, w.t)
            for x, y, b in zip(board.bill(full), board.bill(path), cap):
                self.assertLess(x-y, w.k)
                self.assertLess(x+3*w.k, b)
            # The entire shifted curve is clipped against the polytope union.
            # Check eight bounding-box corners, even beyond the six tips.
            for shifts in product((-1, 1), (-w.tip, w.tip), (-w.d, w.d)):
                shifted = [tuple(x+w.rho*d for x, d in zip(p, shifts)) for p in path]
                self.assertTrue(board.contains(shifted))
            v = peak_coordinates(board, w, path)
            self.assertEqual(v, u)
            self.assertEqual(normalize(v, cutoff(board, cap, v)), u)
            theta = (F(1, 4*board.n)-w.e)/(1-2*w.e)
            if tiny in u:
                self.assertEqual(normalize(v, theta), (0, 1, 0))

    def test_threshold_ties(self):
        board = Stable([(1, 1, 1, 1), (1, 0, 1, 0)])
        cap = board.caps(F(1, 2), [F(9, 4), F(5, 4)])
        bad = [face for face in supports(board.n) if not accepts(board, cap, face)]
        for v in product(map(F, (-1, 0, 1, 2, 3)), repeat=board.n):
            exact = max([F(0)]+[min(v[i] for i in f) for f in bad])
            self.assertEqual(cutoff(board, cap, v), exact)
            if max(v) > exact:
                u = normalize(v, exact)
                self.assertTrue(accepts(board, cap, tuple(i for i, x in enumerate(u) if x)))
        with self.assertRaises(ValueError):
            normalize((0, 1, 1), 1)

    def test_larger_ordinary_window(self):
        board = Stable([(1, 1, 1), (0, F(1, 2), 1)])
        w = window(board, F(1, 2), full_trim=True)
        self.assertEqual(w.rho, 704*window(board, F(1, 2)).rho)
        omitted = set()
        for u in ((1, 0, 0), (0, 0, 1), (0, F(1, 3), F(2, 3))):
            path = board.canonical(u, w.e)
            body = path[1:-1]
            omitted.add(tuple(x-y for x, y in zip(board.bill(path), board.bill(body))))
            self.assertEqual(peak_coordinates(board, w, body), u)
            for sign in (-1, 1):
                self.assertTrue(board.contains([(x+sign*w.rho, y+sign*w.rho*w.tip,
                                                 z+sign*w.rho*w.d) for x, y, z in body]))
        self.assertEqual(len(omitted), 1)

    def test_noisy_observer(self):
        # Components are {0,1} and {2}. Try all extreme sign patterns.
        board = Stable([(F(1, 2), F(1, 2), 1)])
        cap = board.caps(F(1, 2), [F(5, 4)])
        w = window(board, F(1, 2))
        delta = F(1, 4*board.n)
        eta = (F(1, 2)-2*w.k-board.n*(delta+w.rho))/(2*board.n)*F(999, 1000)
        self.assertEqual([f for f in supports(board.n) if accepts(board, cap, f)],
                         [(0,), (1,), (2,), (0, 1)])
        for u in [(F(i, 8), F(8-i, 8), 0) for i in range(9)]+[(0, 0, 1)]:
            path = trim(board.canonical(u, w.e), w.t)
            data = peak_coordinates(board, w, path)
            peaks = [board.m-w.e-w.rho-(1-2*w.e)*x for x in data]
            for err in product((-eta, eta), repeat=board.n):
                chosen = [i for i, (x, d) in enumerate(zip(peaks, err))
                          if board.m-x-d > delta+w.rho+eta]
                self.assertTrue(chosen)
                self.assertTrue(all(u[i] > 0 for i in chosen))

    def test_generator_loop(self):
        # Free cyclic presentation. Test exact decoding on all twelve legs,
        # including a near-zero positive coordinate suppressed by the fixed threshold.
        kit = presentation(1, [])
        w = window(kit.model, min(kit.radius))
        walk = kit.loop([1])
        self.assertEqual((len(walk), walk[0]), (13, walk[-1]))
        for edge in pairwise(walk):
            for t in (w.e/10, F(1, 2)):
                path = trim(kit.sample(edge, t, w.e), w.t)
                v = peak_coordinates(kit.model, w, path)
                u = normalize(v, cutoff(kit.model, kit.caps[()], v))
                self.assertEqual((u[edge[0]], u[edge[1]]), (1-t, t))
                self.assertTrue(all(x+3*w.k <= b
                                    for x, b in zip(kit.model.bill(path), kit.caps[()])))

    def test_birth_cutoffs(self):
        # Two disconnected circles born late, followed by a joining bridge.
        board, _ = births((1, 2), ((0, 0, 1), (1, 1, 2), (0, 1, 3)))
        peak = board.units[0]
        w = window(board, board.margin, peak)
        delta = F(1, board.rate)
        cuts = {}
        for j, nxt in pairwise(sorted(board.limits)):
            upper = F(board.units[j]-1, peak)+board.n*(delta+3*w.rho)
            lower = F(2*board.units[j]-1, 2*peak)-2*w.k
            self.assertLess(upper, lower)
            cuts[nxt] = (lower+upper)/2
        for face in [(i,) for i in range(board.n)]+list(board.edges):
            first = min(board.births[i] for i in face)
            lo = sum(board.widths[i]+2*w.rho for i in face)
            lo += (board.n-len(face))*(delta+w.rho)
            self.assertLess(lo, cuts[first])
            for t, limits in board.limits.items():
                least = board.n*board.m-limits[0]/2-2*w.k
                for total in (least, lo):
                    if least <= total <= lo:
                        active = [i for i in face if total < cuts[board.births[i]]]
                        self.assertTrue(active)
                        self.assertTrue(all(board.births[i] <= t for i in active))

    def test_outer_path(self):
        # Shift a short detour outside the nominal center set but within rho P.
        # This fits the largest permitted housing at minimum loose body size.
        board = Stable([(1, 1), (0, 1)])
        w = window(board, F(1, 2))
        cap = board.caps(F(1, 2), [F(5, 4), F(5, 4)])
        path = trim(board.canonical((1, 0), w.e), w.t)
        reset = board.height
        q = (F(0), board.rise, reset)
        r = (w.rho, board.rise, reset)
        path[reset:reset+1] = [path[reset], q, r, q, path[reset]]
        self.assertFalse(board.contains(path))
        self.assertTrue(board.contains([q if p == r else p for p in path]))
        self.assertTrue(all(a <= b+w.k for a, b in zip(board.bill(path), cap)))
        v = peak_coordinates(board, w, path)
        self.assertEqual(normalize(v, cutoff(board, cap, v)), (1, 0))


if __name__ == '__main__':
    unittest.main()

"""One height meter and the obstruction to weighted threshold encodings."""
from fractions import Fraction as F
from itertools import combinations, pairwise, permutations, product
import unittest

if __package__:
    from .incidence_limits import Solid, faces, grouped_rows, limits, linear_rows, stabilize, static
    from .loop_space import presentation, realize
else:
    from incidence_limits import Solid, faces, grouped_rows, limits, linear_rows, stabilize, static
    from loop_space import presentation, realize


def gates(factors):
    """List of graph factors, each given by cycle ranks of its components.

    Return closed boxes in (xmin,xmax,ymin,ymax,zmin,zmax) order.
    """
    if not factors or any(not row or any(type(b) is not int or b < 0 for b in row)
                          for row in factors):
        raise ValueError('Need at least one nonempty factor with nonnegative ranks')
    width = max(sum(2*b+2 for b in row)-1 for row in factors)
    boxes = [(0, width, 0, 3, 2*i, 2*i+1) for i in range(len(factors)+1)]
    for i, row in enumerate(factors):
        left, z = 0, 2*i+1
        for rank in row:
            right = left+2*rank+1
            boxes.extend(((left, right, 0, 1, z, z+1),
                          (left, right, 2, 3, z, z+1)))
            boxes.extend((x, x+1, 1, 2, z, z+1) for x in range(left, right, 2))
            left = right+1
    return boxes


def slice_ranks(boxes, height):
    """Connected components and 1-Euler characteristic of the planar slice."""
    cells = {(x, y) for a, b, c, d, lo, hi in boxes if lo <= height <= hi
             for x in range(a, b) for y in range(c, d)}
    ranks = []
    while cells:
        todo = [cells.pop()]
        component = set()
        while todo:
            x, y = todo.pop()
            component.add((x, y))
            for u, v in product(range(x-1, x+2), range(y-1, y+2)):
                if (u, v) in cells:
                    cells.remove((u, v))
                    todo.append((u, v))
        edges, vertices = set(), set()
        for x, y in component:
            cycle = ((x, y), (x+1, y), (x+1, y+1), (x, y+1), (x, y))
            vertices.update(cycle)
            edges.update(frozenset(pair) for pair in pairwise(cycle))
        ranks.append(1-len(vertices)+len(edges)-len(component))
    return sorted(ranks)


def mix(p, q, s):
    return tuple(a+s*(b-a) for a, b in zip(p, q))


def move_in_band(simplex, weights, lower, target):
    """Shift a point in a unit height gap by normalizing both sets of weights."""
    def center(low):
        group = [(v, w) for v, w in zip(simplex, weights, strict=True)
                 if (v[2] <= lower) == low]
        mass = sum(w for _, w in group)
        return tuple(F(sum(w*v[k] for v, w in group), mass) for k in range(3))
    a, b = center(True), center(False)
    return mix(a, b, F(target-a[2], b[2]-a[2]))


def legal(boxes, path):
    for p, q in pairwise(path):
        intervals = []
        for box in boxes:
            lo, hi = 0, 1
            for a, b, x, y in zip(box[::2], box[1::2], p, q):
                if min(x, y) > b or max(x, y) < a:
                    break
                if x != y:
                    s, t = sorted((F(a-x, y-x), F(b-x, y-x)))
                    lo, hi = max(lo, s), min(hi, t)
            else:
                if lo <= hi:
                    intervals.append((lo, hi))
        end = 0
        for a, b in sorted(intervals):
            if a > end:
                break
            end = max(end, b)
        if end < 1:
            return False
    return True


def effort(path):
    return sum(abs(p[2]-q[2]) for p, q in pairwise(path))


def straighten(path, slack):
    """Unit height grid. Insert all knots of the adjusted running maximum."""
    if not 0 <= slack < 2:
        raise ValueError('Use the near-minimum regime')
    d = F(slack, 2)
    high = path[0][2]
    for p, q in pairwise(path):
        levels = [high]
        for i in range(path[-1][2]+1):
            levels.extend((i, i+d))
        cuts = {F(0), F(1)}
        cuts.update(F(z-p[2], q[2]-p[2]) for z in levels if p[2] < z < q[2])
        for t in sorted(cuts):
            x, y, z = mix(p, q, t)
            high = max(high, z)
            floor = high // 1
            adjusted = floor+max(0, (high-floor-d)/(1-d))
            yield (x, y, z), (x, y, adjusted)


def check_top(rows, cap):
    """Inspect every top heavy face and every pair of extending light labels."""
    p = len(rows)
    labels = range(len(rows[0]))
    light = {i for i in labels if all(3*r[i] <= cap for r in rows)}

    def face(s):
        return all(sum(r[i] for i in s) <= cap for r in rows)

    checks = 0
    for s in combinations(set(labels)-light, 2*p):
        if not face(s):
            continue
        allowed = [i for i in light if face(s+(i,))]
        for a, b in combinations(allowed, 2):
            for v in s:
                if not face((a, b, v)):
                    raise AssertionError((s, a, b, v))
                checks += 1
    return checks


class AxisChecks(unittest.TestCase):
    def test_projective_plane(self):
        triangles = [(1, 2, 3), (1, 2, 4), (1, 3, 5), (1, 4, 6), (1, 5, 6),
                     (2, 3, 6), (2, 4, 5), (2, 5, 6), (3, 4, 5), (3, 4, 6)]
        cocycle = {(2, 5), (2, 6), (3, 4), (3, 6), (4, 5)}
        for edge in combinations(range(1, 7), 2):
            self.assertEqual(sum(set(edge) <= set(t) for t in triangles), 2)
        for t in triangles:
            self.assertEqual(sum(e in cocycle for e in combinations(t, 2)) % 2, 0)
        self.assertEqual(sum((a, b) in cocycle and (b, c) in cocycle
                             for a, b, c in triangles) % 2, 1)
        model, caps, labels = static(triangles, grouped=True)
        self.assertEqual(len(labels), 181)
        for i, j in combinations(range(len(labels)), 2):
            a, b = set(labels[i]), set(labels[j])
            self.assertEqual(all(row.get(i, 0)+row.get(j, 0) <= 1 for row in model.groups),
                             a < b or b < a)
        stable, adjusted, radii = stabilize(model, {(): caps})
        self.assertEqual(len(adjusted[()]), 13)
        self.assertEqual(min(radii), F(1, 262141))
        first = next(t for t in labels if len(t) == 3)
        chain = [labels.index(first[:i]) for i in (1, 2, 3)]
        path = stable.canonical([F(int(i in chain), 3) for i in range(len(labels))])
        for cost, limit, margin in zip(stable.bill(path), adjusted[()], radii, strict=True):
            self.assertLessEqual(cost+margin, limit)

    def test_packed_ranks(self):
        self.assertEqual(static([], grouped=True)[1:], static([])[1:])
        with self.assertRaises(ValueError):
            grouped_rows([(0, 1)], [1, 1])
        with self.assertRaises(ValueError):
            grouped_rows([(0,)], [1], group_size=0)
        for facets in ([(0,), (1,)], [(0, 1), (1, 2), (2, 0)],
                       [(0, 1, 2), (0, 1, 3)], [(0, 1, 2, 3)]):
            h = max(map(len, facets))
            base = sorted(faces(facets), key=lambda s: (len(s), s))
            model, _, labels = static(facets, grouped=True)
            self.assertEqual(len(model.groups), limits(h, grouped=True))
            self.assertEqual(labels, static(facets)[2])
            for q in range(1, max(2, h)):
                rows = tuple(grouped_rows(labels, list(map(len, base)), group_size=q))
                if q >= h-1:
                    self.assertEqual(rows, model.groups)
                self.assertEqual(len(rows), max(1, 2*h*sum((j+q-1)//q for j in range(1, h))))
                for i, j in combinations(range(len(labels)), 2):
                    left, right = set(labels[i]), set(labels[j])
                    self.assertEqual(all(row.get(i, 0)+row.get(j, 0) <= 1 for row in rows),
                                     left < right or right < left)
                # Pair rejection excludes all nonchains. Check full chains too.
                lookup = {frozenset(t): i for i, t in enumerate(labels)}
                for label in labels:
                    if len(label) != h:
                        continue
                    for order in permutations(label):
                        chain = [lookup[frozenset(order[:j])] for j in range(1, h+1)]
                        self.assertTrue(all(sum(row.get(i, 0) for i in chain) <= 1 for row in rows))
                board = Solid(len(labels), rows)
                _, adjusted, radius = stabilize(board, {(): board.limits([1]*len(rows))})
                self.assertEqual(len(adjusted[()]), 1+len(rows))
                self.assertGreater(min(radius), 0)

    def test_shared_row_margin(self):
        for width in range(1, 6):
            for m in range(2, 16):
                scores = [0]
                for _ in range(m-1):
                    scores.append(width*scores[-1]+1)
                scores.reverse()
                den = width*scores[0]
                self.assertEqual(den, sum(width**i for i in range(1, m)))
                for i, score in enumerate(scores):
                    cap = 2*den+1
                    low = den-width*score
                    self.assertEqual(cap-2*(low+width*score), 1)
                    if i:
                        self.assertEqual(2*(low+scores[i-1])-cap, 1)
                    for j, upper in enumerate(scores):
                        self.assertEqual(2*(low+upper) < cap, j >= i)

    def test_four_orders(self):
        # Complete three-partite complexes include every permitted color pattern.
        for sizes in [(1, 1, 1), (1, 2, 4), (3, 3, 3)]:
            colors = [[i+3*j for j in range(n)] for i, n in enumerate(sizes)]
            facets = list(product(*colors))
            labels = sorted(faces(facets))
            by_vertex = {x: i for i, cls in enumerate(colors) for x in cls}
            rows = linear_rows(labels, by_vertex)
            self.assertEqual(len(rows), 16)
            for i, j in combinations(range(len(labels)), 2):
                a, b = set(labels[i]), set(labels[j])
                self.assertEqual(all(row.get(i, 0)+row.get(j, 0) <= 1 for row in rows),
                                 a < b or b < a)
            lookup = {s: i for i, s in enumerate(labels)}
            for t in facets:
                for v in permutations(t):
                    chain = [lookup[tuple(sorted(v[:k]))] for k in range(1, 4)]
                    self.assertTrue(all(sum(row.get(i, 0) for i in chain) <= 1 for row in rows))
        with self.assertRaises(ValueError):
            static([(0, 1)], grouped=True, linear=True)

    def test_grouped_commutator(self):
        word = (1, 2, -1, -2)
        plain, grouped = (presentation(2, [word], grouped=g) for g in (False, True))
        linear = presentation(2, [word], linear=True)
        self.assertEqual(linear.paths, plain.paths)
        self.assertEqual(grouped.grades, plain.grades)
        self.assertEqual(grouped.paths, plain.paths)
        self.assertEqual([sum(len(s) == i for s in grouped.grades) for i in (1, 2, 3)],
                         [18, 54, 36])
        self.assertEqual(grouped.loop(word), plain.loop(word))
        self.assertEqual(len(grouped.loop(word))-1, 48)
        for kit, count, den, cells, height in ((plain, 19, 436, 41472, 25920),
                                             (linear, 17, 179, 37064, 23328),
                                               (grouped, 13, 2**57-3, 32400, 18144)):
            self.assertEqual(kit.model.n, 648)
            self.assertEqual(kit.caps[()][0], 2523311)
            self.assertEqual(kit.model.n*kit.model.height, height)
            self.assertEqual(len(kit.radius), count)
            self.assertEqual(min(kit.radius), F(1, den))
            self.assertEqual(sum(1 for _ in kit.model.cells()), cells)
            for a, b in pairwise(kit.loop(word)):
                cost = kit.model.caps(1, [r[a]+r[b] for r in kit.model.rows])
                self.assertTrue(all(c+d <= limit for c, d, limit in
                                    zip(cost, kit.radius, kit.caps[()], strict=True)))

    def test_grouped_grades(self):
        kit = realize([(0,), (1,)], [((2,), (1, -2))], [(0,), (1,), (2,)], grouped=True)
        self.assertEqual(len(kit.radius), 14)
        self.assertEqual(len({v[:-1] for v in kit.caps.values()}), 1)
        for x in (1, 2):
            for a, b in pairwise(kit.loop([x])):
                cost = kit.model.caps(1, [r[a]+r[b] for r in kit.model.rows])
                for g, caps in kit.caps.items():
                    legal = all(c <= limit for c, limit in zip(cost, caps, strict=True))
                    self.assertEqual(legal, x == 1 or g != (0,))

    def test_slices(self):
        for factors in ([[1]]*12, [[0, 2, 3], [1], [3, 1]], [[0], [0, 0]]):
            boxes = gates(factors)
            for j in range(4*len(factors)+3):
                expected = sorted(factors[j//4]) if j % 4 == 3 else [0]
                self.assertEqual(slice_ranks(boxes, F(j, 2)), expected)

    def test_nonregular_slice(self):
        # Triangles meet the middle level only at the ends of a horizontal edge.
        a, b = (0, 0, 1), (0, 2, 1)
        for lower, apex in enumerate((a, b)):
            z = 2*lower
            tri = ((-1, apex[1], z), (1, apex[1], z), apex)
            section = set()
            for s in (0, F(1, 2), 1):
                for d in (F(1, 2), F(1, 32), F(1, 1024)):
                    weights = (s*d, (1-s)*d, 1-d)
                    self.assertEqual(move_in_band(tri, weights, lower, 1), apex)
                    point = move_in_band(tri, weights, lower, 1+(z-1)*d)
                    self.assertEqual(point, mix(apex, mix(tri[1], tri[0], s), d))
                    section.add(move_in_band(tri, weights, lower, lower+F(1, 2)))
            self.assertEqual(len(section), 3)
        # A straddling tetrahedron has different heights within both groups.
        tet = ((0, 0, -1), (2, 0, 0), (0, 3, 1), (0, 0, 2))
        self.assertEqual(move_in_band(tet, [F(1, 4)]*4, 0, 0), (F(3, 4), F(3, 8), 0))
        weights = (F(1, 8), F(1, 4), F(5, 8))
        for target in (0, F(1, 2), 1):
            self.assertEqual(move_in_band(tet, (*weights, 0), 0, target),
                             move_in_band(tet[:3], weights, 0, target))

    def test_reversal(self):
        boxes = gates([[1], [1]])
        # Going to the middle of the hole is legal only in the room.
        path = [(0, 0, 0), (0, 0, F(19, 10)), (0, 0, 1),
                (F(3, 2), F(3, 2), 1), (3, 3, 1), (3, 3, 5)]
        self.assertTrue(legal(boxes, path))
        self.assertEqual(effort(path), F(34, 5))
        naive = [(0, 0, 0), (0, 0, F(19, 10)), (F(3, 2), F(3, 2), F(19, 10)),
                 (3, 3, F(19, 10)), (3, 3, 5)]
        self.assertFalse(legal(boxes, naive))
        pairs = list(straighten(path, F(9, 5)))
        for i in range(11):
            new = [mix(p, q, F(i, 10)) for p, q in pairs]
            self.assertTrue(legal(boxes, new))
            self.assertLessEqual(effort(new), effort(path))
        self.assertEqual(effort(new), 5)

    def test_sharp_threshold(self):
        boxes = [(0, 1, 0, 1, 0, 1), (2, 5, 0, 1, 0, 1),
                 (0, 3, 0, 1, 2, 3), (4, 5, 0, 1, 2, 3)]
        boxes.extend((x, x+1, 0, 1, 1, 2) for x in (0, 2, 4))
        path = [(0, 0, 0), (0, 0, 2), (2, 0, 2),
                (2, 0, 1), (4, 0, 1), (4, 0, 3)]
        self.assertTrue(legal(boxes, path))
        self.assertEqual(effort(path), 5)
        self.assertEqual([len(slice_ranks(boxes, z)) for z in (0, 1, F(3, 2), 2, 3)],
                         [2, 2, 3, 2, 2])

    def test_heavy_pairs(self):
        # Capacity 12. Check every possible allocation in one row of a
        # 2p-heavy face to its two heavy witnesses, the remaining mass,
        # and a pair of light extensions.
        count = 0
        for a, b, rest, u, v in product(range(5, 8), range(5, 8),
                                        range(3), range(5), range(5)):
            if a+b+rest+max(u, v) <= 12:
                self.assertLessEqual(max(a, b, rest)+u+v, 12)
                count += 1
        self.assertGreater(count, 0)
        for p in range(1, 8):
            rows = [[5*int(j//2 == i) for j in range(2*p)]+[2, 2, 2] for i in range(p)]
            self.assertEqual(check_top(rows, 12), 6*p)


if __name__ == '__main__':
    unittest.main()

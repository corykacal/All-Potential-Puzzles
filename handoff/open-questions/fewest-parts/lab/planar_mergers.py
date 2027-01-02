"""One travel reading: count solution components from a planar height diagram.

See research/spaces/planar_mergers.md. A critical section component is a disk
with holes. Its boundary circles are 0 (outside), 1, 2, ... An edge is
    (low, high, gap, circles, at_low, at_high)
where the middle section has `circles` boundary circles, again 0 is the
outside, and at_low[d] is the circle of the middle section beyond which
circle d of the lower critical section lies. Same for at_high.

The second half builds a region of four dimensional boxes in which exactly k
solution components merge into one.
"""

from math import inf


class Crossing(Exception):
    """A killed curve separates two or more live circles on each side."""


class Planar:
    def __init__(self, start, finish, circles, edges, cap):
        self.start, self.finish, self.circles, self.cap = start, finish, dict(circles), cap
        self.edges = {}
        for i, (u, v, gap, n, low, high) in enumerate(edges, 1):
            low, high = tuple(low), tuple(high)
            assert gap > 0 and n > 0
            assert len(low) == self.circles[u] and len(high) == self.circles[v]
            assert all(0 <= b < n for b in low + high)
            self.edges[i] = u, v, gap, n, low, high
            self.edges[-i] = v, u, gap, n, high, low
        self.memo = {}

    @staticmethod
    def sides(far, dead, b):
        """Live circles beyond b, and live circles on the other side of b."""
        live = [d for d in range(len(far)) if d not in dead]
        return [d for d in live if far[d] == b], [d for d in live if far[d] != b]

    def full(self, far, n, dead):
        """Does the middle section reach the whole group of the filled section?"""
        live = len(far) - len(dead)
        return live <= 1 or all(len(self.sides(far, dead, b)[0]) <= 1 for b in range(n))

    def dead(self, v, slack):
        """Circles of section v that can be erased with the given extra travel."""
        if (v, slack) in self.memo:
            return self.memo[v, slack]
        out = set()
        for a, w, gap, n, near, beyond in self.edges.values():
            if a != v or 2 * gap > slack:
                continue
            there = self.dead(w, slack - 2 * gap)
            for b in range(n):
                if all(self.sides(beyond, there, b)):
                    continue
                one, two = self.sides(near, (), b)
                if len(one) == 1:
                    out.update(one)
                elif len(two) == 1:
                    out.update(two)
                elif one and two:
                    raise Crossing(v, slack)
        if self.circles[v] - len(out) <= 1:
            out = set(range(self.circles[v]))
        self.memo[v, slack] = frozenset(out)
        return self.memo[v, slack]

    def walks(self):
        stack = [(self.start, (), 0)]
        while stack:
            v, word, cost = stack.pop()
            if v == self.finish:
                yield word, self.cap - cost
            for i, (a, b, gap, *_) in self.edges.items():
                if a == v and cost + gap <= self.cap:
                    stack.append((b, word + (i,), cost + gap))

    def fixed_walk(self, word, slack):
        """One or infinity: classes of labels on this walk, erasing within slack."""
        visits = [self.start] + [self.edges[i][1] for i in word]
        # Drop erased circles and keep, for each live circle, its two readings.
        rooms = []
        for j, v in enumerate(visits):
            gone = self.dead(v, slack)
            left = self.edges[word[j-1]][5] if j else None
            right = self.edges[word[j]][4] if j < len(word) else None
            rooms.append([(left and left[d], right and right[d])
                          for d in range(self.circles[v]) if d not in gone])
        sizes = [self.edges[i][3] for i in word]
        while sizes:
            for j, n in enumerate(sizes):
                down = [[d for d in rooms[j] if d[1] == b] for b in range(n)]
                up = [[d for d in rooms[j+1] if d[0] == b] for b in range(n)]
                if ((len(rooms[j]) <= 1 or max(map(len, down)) <= 1)
                        and (len(rooms[j+1]) <= 1 or max(map(len, up)) <= 1)):
                    break
            else:
                return inf
            if len(rooms[j]) <= 1 or len(rooms[j+1]) <= 1:
                merged = []
            else:
                merged = [(a[0][0], b[0][1]) for a, b in zip(down, up) if a and b]
            rooms[j:j+2] = [merged if len(merged) > 1 else []]
            del sizes[j]
        return 1 if len(rooms[0]) <= 1 else inf

    def table(self):
        """Number of components above each reduced walk."""
        out = {}
        for word, slack in self.walks():
            simple = []
            for i in word:
                if simple and simple[-1] == -i:
                    simple.pop()
                else:
                    simple.append(i)
            key = tuple(simple)
            if key == word:
                here = self.fixed_walk(word, slack)
            else:
                turns = [j for j in range(len(word)-1) if word[j] == -word[j+1]]
                stuck = all(not self.full(self.edges[word[j]][5], self.edges[word[j]][3],
                                          self.dead(self.edges[word[j]][1], slack)) for j in turns)
                here = inf if stuck else 1
            out[key] = max(out.get(key, 1), here)
        return out

    def count(self):
        return sum(self.table().values())


# Four dimensional example ------------------------------------------------

def winding_tube(k):
    """A closed chain of unit cubes that runs k times around a square hole.

    Spiral outward at level 0, then return to the start at level 2.
    """
    corners = [(2, 0, 0)]
    for r in range(2, 2 * k + 1, 2):
        corners += [(r, r, 0), (-r, r, 0), (-r, -r, 0), (r, -r, 0)]
        if r < 2 * k:
            corners += [(r + 2, -r, 0)]
    if k > 1:
        top = 2 * k
        corners += [(top, -top, 2), (top, -2, 2), (2, -2, 2), (2, 0, 2)]
    corners += [(2, 0, 0)]
    path = []
    for a, b in zip(corners, corners[1:]):
        step = tuple((q > p) - (q < p) for p, q in zip(a, b))
        while a != b:
            path.append(a)
            a = tuple(p + s for p, s in zip(a, step))
    return path


def merging_boxes(k):
    """Regions of unit cubes: the ball, the ring and the tube inside both."""
    size = 2 * k + 1
    ball = {(x, y, z) for x in range(-size, size+1) for y in range(-size, size+1)
            for z in range(-1, 4)}
    ring = {c for c in ball if max(abs(c[0]), abs(c[1])) >= 1}
    return ball, ring, winding_tube(k)


def preimage_parts(k, sheets):
    """Components of the tube lifted to the cyclic cover of the ring."""
    path = winding_tube(k)
    seen, parts = set(), 0
    nodes = {(i, s) for i in range(len(path)) for s in range(sheets)}

    def crossing(a, b):                # cut: between y = -1 and y = 0 at x > 0
        return (a[0] > 0) * ((a[1] < 0 <= b[1]) - (b[1] < 0 <= a[1]))

    for node in nodes:
        if node in seen:
            continue
        parts += 1
        stack = [node]
        seen.add(node)
        while stack:
            i, s = stack.pop()
            for j in ((i+1) % len(path), (i-1) % len(path)):
                nxt = j, (s + crossing(path[i], path[j])) % sheets
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
    return parts

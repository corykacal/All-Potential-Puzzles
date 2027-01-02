#!/usr/bin/env python3
"""Straight bars that collide in pairs: greedy play, medians and corners.

Bar i has the positions 0 .. sizes[i]-1.  studs[i, j], with i < j, is the set of pairs (position of i, position of
j) that collide.  A step moves one bar by one position.  A corner is (i, up, a, j, up, b): bar i may not be at or
beyond a while bar j is at or beyond b, where beyond means higher if the flag is true and lower otherwise.

The theorems are in research/bars/three_positions.md and proofs/CornerContacts.lean.

bars_of(graph) turns a finite median graph into bars with two positions and a list of studs whose poses and steps
are the vertices and edges of the graph (proofs/MedianGraphs.lean).

Run  python -B lab/corner_contacts.py        small contacts of two short bars that defeat greedy play
"""
from collections import deque
from itertools import combinations, product


def side(up, a, x):
    return x >= a if up else x <= a


def hits(corner, pose):
    i, u, a, j, v, b = corner
    return side(u, a, pose[i]) and side(v, b, pose[j])


def greedy(sizes, corners, start, goal):
    """(play, number of poses tested).  The play is the list of bars that move, each one position toward its goal.
    It is None if the goal cannot be reached.  Start and goal must be legal."""
    pose, play, tests = list(start), [], 0
    while pose != list(goal):
        for i, (x, y) in enumerate(zip(pose, goal)):
            if x == y:
                continue
            pose[i] = x + (1 if x < y else -1)
            tests += 1
            if not any(hits(c, pose) for c in corners):
                play.append(i)
                break
            pose[i] = x
        else:
            return None, tests
    return play, tests


def studs_of(sizes, corners):
    """The colliding pairs of a list of corners."""
    studs = {}
    for i, u, a, j, v, b in corners:
        if i > j:
            i, u, a, j, v, b = j, v, b, i, u, a
        cells = {(x, y) for x in range(sizes[i]) for y in range(sizes[j]) if side(u, a, x) and side(v, b, y)}
        studs[i, j] = studs.get((i, j), set()) | cells
    return studs


def corners_of(m, n, cells):
    """The corners of an m by n grid that lie inside the set of cells and are as large as possible,
    or None if they do not cover it."""
    inside = []
    for u, a, v, b in product((False, True), range(m), (False, True), range(n)):
        block = {(x, y) for x in range(m) for y in range(n) if side(u, a, x) and side(v, b, y)}
        if block <= cells:
            inside.append((block, (0, u, a, 1, v, b)))
    if set().union(*(block for block, _ in inside)) != cells:
        return None
    return [c for block, c in inside if not any(block < other for other, _ in inside)]


def legal_poses(sizes, studs):
    return {p for p in product(*map(range, sizes)) if all((p[i], p[j]) not in s for (i, j), s in studs.items())}


def steps(pose):
    for i, x in enumerate(pose):
        for y in (x - 1, x + 1):
            yield i, pose[:i] + (y,) + pose[i + 1:]


def flood(poses, start):
    """Distances from the start inside the set of poses."""
    far, queue = {start: 0}, deque([start])
    while queue:
        p = queue.popleft()
        for _, q in steps(p):
            if q in poses and q not in far:
                far[q] = far[p] + 1
                queue.append(q)
    return far


def pieces(poses):
    left = set(poses)
    while left:
        piece = set(flood(left, next(iter(left))))
        left -= piece
        yield piece


def trap(piece):
    """A start and a goal in the piece where no step brings a bar nearer to its goal, or None."""
    for p in sorted(piece):
        near = {(i, q[i] > p[i]) for i, q in steps(p) if q in piece}
        for q in sorted(piece):
            if p != q and not any(x != y and (i, y > x) in near for i, (x, y) in enumerate(zip(p, q))):
                return p, q
    return None


def median(p, q, r):
    return tuple(sorted(t)[1] for t in zip(p, q, r))


def closed(piece):
    return all(median(*t) in piece for t in combinations(piece, 3))


def surrounded(piece, studs):
    """Is some colliding pair surrounded?  Each choice of a side of both positions, ends included, holds a pose."""
    return any(all(any(side(u, x, p[i]) and side(v, y, p[j]) for p in piece)
                   for u in (False, True) for v in (False, True))
               for (i, j), cells in studs.items() for x, y in cells)


def cut_by_corners(sizes, piece):
    """Does every pose outside the piece lie in a corner of two bars that the piece avoids?"""
    for r in product(*map(range, sizes)):
        if r not in piece and not any(
                not any(side(u, r[i], p[i]) and side(v, r[j], p[j]) for p in piece)
                for i, j in combinations(range(len(sizes)), 2) for u in (False, True) for v in (False, True)):
            return False
    return True


def distances(graph):
    """graph: vertex -> set of neighbors."""
    far = {}
    for v in graph:
        far[v], queue = {v: 0}, deque([v])
        while queue:
            x = queue.popleft()
            for y in graph[x]:
                if y not in far[v]:
                    far[v][y] = far[v][x] + 1
                    queue.append(y)
    return far


def is_median(graph):
    """Connected, and for every three vertices exactly one vertex on shortest paths between each two of them."""
    far = distances(graph)
    if any(len(row) < len(graph) for row in far.values()):
        return False

    def on(x, m, y):
        return far[x][m] + far[m][y] == far[x][y]

    return all(sum(on(x, m, y) and on(y, m, z) and on(x, m, z) for m in graph) == 1
               for x, y, z in combinations(graph, 3))


def bars_of(graph):
    """(sides, studs) for a median graph.  There is one bar with two positions for each way to cut the graph in two
    along an edge.  It stands at 1 for the vertices in its side.  The studs are the pairs that no vertex uses."""
    far = distances(graph)
    base = min(graph)
    walls = {frozenset(v for v in graph if far[a][v] < far[b][v])
             for a in graph for b in graph[a] if far[base][b] < far[base][a]}
    sides, studs = sorted(walls, key=lambda w: (len(w), sorted(w))), {}
    for i, j in combinations(range(len(sides)), 2):
        unused = set(product((0, 1), repeat=2)) - {(int(v in sides[i]), int(v in sides[j])) for v in graph}
        if unused:
            studs[i, j] = unused
    return sides, studs


def main():
    for m, n in ((2, 3), (3, 3), (2, 4), (3, 4)):
        grid, found = list(product(range(m), range(n))), []
        for k in range(1, 3):
            for cells in combinations(grid, k):
                poses = legal_poses((m, n), {(0, 1): set(cells)})
                if len(list(pieces(poses))) == 1 and trap(poses):
                    start, goal = trap(poses)
                    found.append((cells, start, goal, flood(poses, start)[goal]))
        print(f"bars with {m} and {n} positions: {len(found)} traps with one or two studs")
        for cells, start, goal, far in found[:3]:
            sum_ = sum(abs(x - y) for x, y in zip(start, goal))
            print(f"   studs {cells}: from {start} to {goal} takes {far} steps, the distances add up to {sum_}")


if __name__ == "__main__":
    main()

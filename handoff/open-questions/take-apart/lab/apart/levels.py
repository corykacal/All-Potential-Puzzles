"""Exact levels of the tower of identical pieces, by a search through all arrangements.

Every group of pieces may slide together, over any distance, in all six directions.
The search knows nothing about the intended solution: it only tests shared cubes.
"""
import sys
from collections import deque
from itertools import combinations
PIECE = None
H = 2
def swap(c): return (c[2], c[1], c[0])
def shapes(k, piece, h=H):
    """k pieces from bottom to top, each turned against the one below."""
    return [frozenset((x, y + h*i, z) for x, y, z in (piece if i % 2 else map(swap, piece))) for i in range(k)]
DIRS = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
def table(a, b):
    """Displacements of b against a at which they share a cube."""
    return frozenset((p[0]-q[0], p[1]-q[1], p[2]-q[2]) for p in a for q in b)
def level(parts, far=60, cap=10**7):
    """Least number of moves until some group can be slid away for good, and the number of arrangements seen."""
    k = len(parts)
    hit = {(i, j): table(parts[i], parts[j]) for i in range(k) for j in range(k) if i != j}
    groups = [g for r in range(1, k) for g in combinations(range(k), r) if 0 not in g]
    home = ((0,0,0),)*k
    dist = {home: 0}; queue = deque([home])
    sides = [(g, [i for i in range(k) if i not in g]) for g in groups]
    while queue:
        s = queue.popleft(); d = dist[s]
        for g, rest in sides:
            rel = [(hit[i, j], s[j][0]-s[i][0], s[j][1]-s[i][1], s[j][2]-s[i][2]) for i in rest for j in g]
            for dx, dy, dz in DIRS:
                t = 1
                while t < far:
                    if any((x+t*dx, y+t*dy, z+t*dz) in h for h, x, y, z in rel): break
                    t += 1
                if t == far: return d + 1, len(dist)
                for u in range(1, t):
                    n = tuple((p[0]+u*dx, p[1]+u*dy, p[2]+u*dz) if i in g else p for i, p in enumerate(s))
                    if n not in dist:
                        dist[n] = d + 1; queue.append(n)
                        if len(dist) > cap: return None, len(dist)
    return 0, len(dist)
if __name__ == '__main__':
    piece = [tuple(map(int, l.split())) for l in open(sys.argv[1])]
    for k in range(2, int(sys.argv[2])+1):
        print(k, 'pieces', level(shapes(k, piece)), 'expected', 2**k-3, flush=True)

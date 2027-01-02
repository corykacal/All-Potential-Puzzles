"""Shortest round trips in the four strips, written out."""
import sys
sys.path.insert(0, 'lab')
from collections import deque
from branched_tracks import Machine, Bars
from test_branched_tracks import RING4, bar_space, demands
bars = Bars(Machine([RING4]))
poses, moves, _ = bar_space(bars)
spot = {frozenset((v,)): 2 * v for v in range(4)}
spot |= {frozenset((v, (v + 1) % 4)): 2 * v + 1 for v in range(4)}
near = {x: [] for x in poses}
for x, y in moves:
    near[x].append(y); near[y].append(x)
start = (3, 1, 1, 1)
far = {(start, 0): None}; queue = deque([(start, 0)])
while queue:
    x, turn = queue.popleft()
    for y in near[x]:
        step = (spot[demands(bars, y)[0]] - spot[demands(bars, x)[0]] + 4) % 8 - 4
        key = (y, turn + step)
        if abs(key[1]) <= 8 and key not in far:
            far[key] = (x, turn); queue.append(key)
for goal in (8, -8):
    key = (start, goal); out = []
    while key: out.append(key); key = far[key]
    out.reverse()
    names = 'SLRN'
    print(goal, len(out) - 1)
    for k, t in out: print('  ', ''.join(names[c] for c in k), t)
# how many poses over each reading
count = {}
for x in poses: count[tuple(sorted(demands(bars, x)[0]))] = count.get(tuple(sorted(demands(bars, x)[0])), 0) + 1
print(count, len(poses), len(moves))

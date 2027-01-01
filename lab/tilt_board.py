"""Two permutation inputs, sparse flat tracks, and exact simultaneous tilt search."""
from collections import deque
from itertools import product

DIRECTIONS = {'U': (0, 1), 'D': (0, -1), 'L': (-1, 0), 'R': (1, 0)}
CODES = ('URDL', 'DRUL')


def port(i):
    return 12*i, 12*i


def tray(f, g):
    """Open cells, with the origin at the first port."""
    n = len(f)
    if not n or any(sorted(p) != list(range(n)) for p in (f, g)):
        raise ValueError("Expected two permutations of the same nonempty set")
    cells = set()

    def line(x, y, u, v):
        assert x == u or y == v
        cells.update(product(range(min(x, u), max(x, u)+1),
                             range(min(y, v), max(y, v)+1)))

    right = [12*i+10 for i in range(n)]
    for bit, mapping in enumerate((f, g)):
        for i, j in enumerate(mapping):
            x, y = port(i)
            c = 2 if i >= j else 4
            z = 12*max(i, j)
            u = z+4*bit+c
            v = 12*min(i, j)-c if bit else z+c
            line(x, y, x, v)
            line(x, v, u, v)
            line(u, v, u, 12*j)
            right[j] = max(right[j], z+10)
    for i, end in enumerate(right):
        line(*port(i), end, 12*i)
    return frozenset(cells)


def tilt(cells, position, action):
    """Read the cells only, with no automaton, phase or permission table."""
    if position not in cells:
        raise ValueError("Bead must start in an open cell")
    dx, dy = DIRECTIONS[action]
    x, y = position
    while (x+dx, y+dy) in cells:
        x, y = x+dx, y+dy
    return x, y


def distances(start, moves):
    """Reachable state -> distance, number of shortest words and a predecessor."""
    result = {start: (0, 1, None)}
    queue = deque([start])
    while queue:
        state = queue.popleft()
        length, count, _ = result[state]
        for action, nxt in moves(state):
            if nxt not in result:
                result[nxt] = length+1, count, (state, action)
                queue.append(nxt)
            elif result[nxt][0] == length+1:
                _, old, back = result[nxt]
                result[nxt] = length+1, old+count, back
    return result


def trace(table, target):
    reverse = []
    while table[target][2] is not None:
        target, action = table[target][2]
        reverse.append(action)
    return tuple(reversed(reverse))


def direct(boards, starts):
    if not boards or len(boards) != len(starts):
        raise ValueError("One starting position per tray")
    return distances(tuple(starts), lambda positions: (
        (key, tuple(tilt(cells, p, key) for cells, p in zip(boards, positions)))
        for key in DIRECTIONS))


def binary(tables, starts):
    if not tables or len(tables) != len(starts):
        raise ValueError("One starting port per table")
    return distances(tuple(starts), lambda states: (
        (bit, tuple(pair[bit][i] for pair, i in zip(tables, states)))
        for bit in (0, 1)))


def first_returns(cells, start, ports):
    """BFS on raw free cells, stopping each branch at the first settled port."""
    todo = [start]
    seen = set()
    goals = set()
    for here in todo:
        for sign in DIRECTIONS:
            pos = tilt(cells, here, sign)
            if pos in ports:
                goals.add(pos)
            elif pos not in seen:
                todo.append(pos)
                seen.add(pos)
    return goals

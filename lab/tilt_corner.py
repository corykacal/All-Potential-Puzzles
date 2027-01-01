"""Blind corner mazes. Find the late optimum without a power-set search."""
if __package__:
    from .tilt_solid import scad
else:
    from tilt_solid import scad


def bypass(h):
    """Return cells and goal. Positive-only price h, ordinary price 3."""
    if type(h) is not int or h < 3:
        raise ValueError('Expected an integer h >= 3')
    d = (h+1)//2
    cells = {(x, d) for x in range(2*d+3)}
    if h % 2 == 0:
        cells.update([(0, -1), (1, -1)])
    for y in range(d):
        cells.update((x, y) for x in range(0, 2*y, 2))
        cells.update((x, y) for x in range(2*y, 2*y+4))
    return frozenset(cells), (2*d+2, d)


def _alt(first, length):
    return (('XY' if first == 0 else 'YX')*((length+1)//2))[:length]


def toward(cells, goal):
    """X and Y are positive. Return a shortest reset using only these, or None.

    Compute both alternating latencies by processing maximal runs. Each
    blocked instruction switches axes without revisiting a state.
    """
    cells = set(cells)
    if goal not in cells or any(x > goal[0] or y > goal[1] for x, y in cells):
        raise ValueError('Expected a goal on the positive corner')
    time = {goal: (0, 0)}
    tips = {goal: (goal, goal)}
    for p in sorted(cells, reverse=True):
        if p == goal:
            continue
        x, y = p
        steps = ((x+1, y), (x, y+1))
        tips[p] = tuple(tips[q][j] if q in cells else p
                        for j, q in enumerate(steps))
        if tips[p] == (p, p):
            return None
        row = [0, 0]
        for j, q in enumerate(tips[p]):
            if q != p:
                row[j] = 1 + time[q][1-j]
        if 0 in row:
            row[row.index(0)] = 1 + max(row)
        time[p] = tuple(row)
    length, start = min((max(t[j] for t in time.values()), j)
                        for j in range(2))
    return _alt(start, length)


def compress(word, k):
    """Return deletion indices and the list of surviving axis-run endpoints.

    Apply to two-axis words of length 2k+m (m>=2) with at most k negative
    calls. The last endpoint may be negative. No maze or BFS is needed.
    """
    m = len(word)-2*k
    if (type(k) is not int or k < 0 or m < 2 or set(word)-set('XYxy')
            or sum(c.islower() for c in word) > k):
        raise ValueError('Expected two axes, spare length >= 2 and at most k negatives')
    left = 0
    erased, result = [], []
    for block in range(m):
        by_axis = {'X': [], 'Y': []}
        for i in range(left, len(word)):
            by_axis[word[i].upper()].append(i)
            if (i-left) % 2:
                continue
            j = (i-left)//2
            axis = 'X' if len(by_axis['X']) > j else 'Y'
            last = by_axis[axis][j]
            if block+1 < m:
                if word[last].islower():
                    continue
            elif i+1 != len(word):
                continue
            erased.extend(t for t in range(left, i+1)
                          if t > last or word[t].upper() != axis)
            result.append(word[last])
            left = i+1
            break
        else:
            raise AssertionError('Missing odd block')
    assert len(erased) == k and left == len(word)
    return tuple(erased), ''.join(result)


def best(h, k):
    """One optimal script for bypass(h), robust against up to k omissions."""
    if type(k) is not int or k < 0:
        raise ValueError('Expected an integer k >= 0')
    if type(h) is not int or h < 3:
        raise ValueError('Expected an integer h >= 3')
    if 3*(k+1) <= h+2*k:
        return ''.join(c*(k+1) for c in 'xYX')
    return _alt(int(h % 2 == 0), h+2*k)


def plate(h, index):
    cells, _ = bypass(h)
    return scad([(x, y, 0) for x, y in cells],
                pitch=18, B=7, a=2, r=1.25, wall=2, plate=index)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('h', type=int, help='length using only X and Y')
    parser.add_argument('-k', type=int, default=1, help='allowed omissions')
    parser.add_argument('--plate', type=int, choices=(0, 1))
    args = parser.parse_args()
    if args.plate is not None:
        print(plate(args.h, args.plate))
    else:
        cells, goal = bypass(args.h)
        for y in range(min(y for x, y in cells), goal[1]+1):
            print(''.join('G' if (x, y) == goal else 'o' if (x, y) in cells else '.'
                          for x in range(goal[0]+1)))
        print('positive', toward(cells, goal))
        word = best(args.h, args.k)
        print('optimal', len(word), word)

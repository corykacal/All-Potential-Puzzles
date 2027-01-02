"""Small examples for research/universal/small_clearance_limit.md.

1. A square part of side 1 in a cavity with two rooms and a neck of width 1 - v. The part may turn.
   The program counts the connected pieces of the set of legal poses (x, y, angle) on a grid. For
   gaps below v / 2 there should be as many as in the tight puzzle, and one fewer above.
2. The tilt of a slab between two rails at gap e. If the contacts on both sides share a stretch of
   width a, the tilt is about 2 e / a. If they meet in one point only, it is about 2 sqrt(e).
3. A unit square in the bend of a corridor of width 1. Random search for turned positions.
4. Repeated squares: the gap at which the last stop opens.

Everything here is computed on grids or by sampling. It proves nothing.
"""
import math

import numpy as np


def pieces(free):
    """Connected pieces of a boolean grid, last axis periodic."""
    label = np.full(free.shape, -1)
    count, sizes = 0, []
    for start in zip(*np.nonzero(free)):
        if label[start] >= 0:
            continue
        stack, label[start], size = [start], count, 0
        while stack:
            x, y, a = stack.pop()
            size += 1
            for dx, dy, da in ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)):
                n = (x + dx, y + dy, (a + da) % free.shape[2])
                if 0 <= n[0] < free.shape[0] and 0 <= n[1] < free.shape[1] \
                        and free[n] and label[n] < 0:
                    label[n] = count
                    stack.append(n)
        sizes.append(size)
        count += 1
    return count, sizes


def square_hits(cx, cy, a, half, box):
    """True where an open square with half side `half`, turned by a, meets the open box."""
    x0, x1, y0, y1 = box
    bx, by, hx, hy = (x0 + x1) / 2, (y0 + y1) / 2, (x1 - x0) / 2, (y1 - y0) / 2
    dx, dy, c, s = cx - bx, cy - by, np.cos(a), np.sin(a)
    r = half * (np.abs(c) + np.abs(s))
    tol = 1e-9
    meets = (np.abs(dx) < hx + r - tol) & (np.abs(dy) < hy + r - tol)
    for ux, uy in ((c, s), (-s, c)):
        meets &= np.abs(dx * ux + dy * uy) < half + hx * np.abs(ux) + hy * np.abs(uy) - tol
    return meets


def two_rooms(e, v=0.2, step=0.05, turns=20):
    """Rooms of 1.6 by 1.6 and a neck of length 0.4 and width 1 - v. Trimmed part, exact walls."""
    w = 1 - v
    walls = [(-3, 0, -3, 5), (3.6, 7, -3, 5), (-3, 7, -3, 0), (-3, 7, 1.6, 5),
             (1.6, 2.0, -3, 0.8 - w / 2), (1.6, 2.0, 0.8 + w / 2, 5)]
    xs = np.arange(0, 3.6 + step / 2, step)
    ys = np.arange(0, 1.6 + step / 2, step)
    angles = np.arange(turns) * (math.pi / 2) / turns
    X, Y, A = np.meshgrid(xs, ys, angles, indexing='ij')
    hit = np.zeros(X.shape, bool)
    for b in walls:
        hit |= square_hits(X, Y, A, 0.5 - e, b)
    return pieces(~hit)


def tilt(upper, lower, e, trials=4000):
    """Largest slope f = p + q x with f <= e on `upper` and the lower face above -e on `lower`.
    The slab has thickness 1 - 2 e in a slot of height 1, up to a shift."""
    best = 0.0
    for q in np.concatenate([np.linspace(0, 4 * math.sqrt(e), trials)]):
        # lower face is f - (1 - 2 e) sqrt(1 + q^2) + 1 >= 0 on lower, f <= 0 on upper
        for s in (q, -q):
            p_max = min(-s * x for x in upper)
            p_min = max((1 - 2 * e) * math.sqrt(1 + s * s) - 1 - s * x for x in lower)
            if p_min <= p_max:
                best = max(best, q)
    return best


def bend(samples=200000, seed=1):
    """Least overlap of a turned unit square with the walls of a bend, divided by the turn."""
    rng = np.random.default_rng(seed)
    a = rng.uniform(0.02, math.pi / 2 - 0.02, samples)
    h = (np.cos(a) + np.sin(a)) / 2
    worst = math.inf
    for spread in (1.0, 0.3, 0.05, 0.0):
        x, y = h + spread * rng.random(samples), h + spread * rng.random(samples)
        # the post fills x > 1, y > 1. Its depth in the square, over the four edge directions
        depth = np.full(samples, math.inf)
        for k in range(4):
            nx, ny = np.cos(a + k * math.pi / 2), np.sin(a + k * math.pi / 2)
            low = np.where((nx >= -1e-12) & (ny >= -1e-12), nx + ny, -math.inf)
            depth = np.minimum(depth, x * nx + y * ny + 0.5 - low)
        for n in (np.array([1.0, 0.0]), np.array([0.0, 1.0])):
            depth = np.minimum(depth, x * n[0] + y * n[1] + h - 1)
        worst = min(worst, (depth / np.minimum(a, math.pi / 2 - a)).min())
    return worst


def squares(k):
    x = 0.5
    for _ in range(k - 1):
        x = x * x
    return x / 4


def main():
    print('two rooms, neck too narrow by 0.2, so the change should come at gap 0.1')
    for e in (0.0, 0.01, 0.03, 0.06, 0.09, 0.11, 0.15):
        n, sizes = two_rooms(e)
        print(f'  gap {e:.2f}: {n} pieces, grid poses {sorted(sizes, reverse=True)}')
    print('tilt of a slab')
    for e in (1e-2, 1e-4, 1e-6):
        wide, point = tilt((0, 1), (0, 1), e), tilt((0, 1), (1, 2), e)
        print(f'  gap {e:g}: shared width 1 gives tilt/e = {wide / e:.3f}, '
              f'one common point gives tilt/sqrt(e) = {point / math.sqrt(e):.3f}')
    print('unit square in a bend, least depth per radian:', round(bend(), 3), '(positive means it never fits)')
    print('gap that opens the last stop after k - 1 squares:',
          ', '.join(f'k={k}: {squares(k):.1e}' for k in range(1, 9)))


if __name__ == '__main__':
    main()

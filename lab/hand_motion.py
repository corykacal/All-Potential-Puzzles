"""Three Landings. Tip one brick from three poses using the same script.

python -B lab/hand_motion.py
python -B lab/hand_motion.py --mat 11
python -B lab/hand_motion.py --open --sides 2 3 5 --target 1 -1

Positions are twice the displacement of the center, in A,B,C order.
The target coefficients scale the primitive displacement of the brick.
"""
import argparse
from collections import deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, pairwise
from math import factorial, gcd, prod
from typing import NamedTuple


HOME = ((1, 2, 3), (0,)*6)
PIVOT = (1, 2, 0, 1, 2, 0)  # initial axis parallel to each edge of the pose cycle


class Result(NamedTuple):
    word: str
    count: int


def geometry(sides):
    """Return primitive gap ratio r:s and the displacement unit."""
    a, b, c = sides
    if not 0 < a < b < c or any(type(x) is not int for x in sides):
        raise ValueError("use three strictly increasing positive integer sides")
    g = gcd(b-a, c-b)
    r, s = (b-a)//g, (c-b)//g
    return r, s, g*(r*r+r*s+s*s)


def target(sides, t, u):
    d = 2*geometry(sides)[2]
    return d*t, d*u, -d*t, -d*u, 0, 0


def footprint(sides, frame):
    """Widths of the three boxes in both horizontal directions."""
    return tuple(sides[(abs(frame[j])-1+i) % 3] for i in range(3) for j in (0, 1))


@lru_cache(maxsize=192)
def commands(sides, frame):
    """Geometry for each continuous quarter roll from a signed pose."""
    out = []
    for j, direction in enumerate("EWNS"):
        axis, sign = j//2, (-1)**j
        pose = list(frame)
        pose[axis], pose[2] = sign*frame[2], -sign*frame[axis]
        delta = [0]*6
        for i in range(3):
            delta[2*i+axis] = sign*sum(sides[(abs(frame[l])-1+i) % 3] for l in (axis, 2))
        out.append((direction, tuple(pose), tuple(delta), footprint(sides, pose)))
    return tuple(out)


def positions(sides, word):
    """Include the start and every landing, with the required centered mat size."""
    geometry(sides)
    frame, xy = HOME
    yield HOME, sides[2]
    for letter in word:
        _, frame, delta, widths = commands(sides, frame)["EWNS".index(letter)]
        xy = tuple(x+y for x, y in zip(xy, delta))
        yield (frame, xy), max(abs(x)+w for x, w in zip(xy, widths))


def minimum_mat(sides, word):
    return max(width for _, width in positions(sides, word))


def plans(sides, t, u, marked=True):
    """Signed half-counts and all minimum connected support completions."""
    r, s, _ = geometry(sides)
    if marked and (t-u) % 2:
        return
    p = (r, s, -r-s)
    signed = tuple((t, u)[i % 2]*p[j] for i, j in enumerate(PIVOT))
    zeros = [i for i in range(6) if not signed[i]]
    for extra in combinations(zeros, 2 if len(zeros) == 3 else 0):
        yield signed, tuple(abs(v)+(i in extra) for i, v in enumerate(signed))


def itinerary(signed, half):
    """One Euler tour. Directions are signs of rolls, independent of traversal sense."""
    left = [2*x for x in half]
    stack, reverse = [0], []
    while stack:
        v = stack[-1]
        e = v if left[v] else (v-1) % 6
        if left[e]:
            left[e] -= 1
            stack.append((2*e+1-v) % 6)
        else:
            reverse.append(stack.pop())
    if any(left):
        raise ValueError("disconnected plan")
    word, used = [], set()
    for v, w in pairwise(reversed(reverse)):
        e = v if w == (v+1) % 6 else w
        negative = signed[e] < 0 or (signed[e] == 0 and e in used)
        word.append(("EW", "NS")[e % 2][negative])
        used.add(e)
    return "".join(word)


def tour_count(signed, half):
    """Last-exit count on the six-cycle, summed over possible winding numbers."""
    if not any(half):
        return 1
    total = 0
    for winding in range(-min(half), min(half)+1):
        a = tuple(x+winding for x in half)
        b = tuple(x-winding for x in half)
        trees = sum(prod(b[:j])*prod(a[j+1:]) for j in range(6))
        orders = prod(factorial(a[i]+b[i-1]-int(i != 0)) for i in range(6))
        parallel = prod(factorial(x) for x in a+b)
        assert (trees*orders) % parallel == 0
        total += trees*orders//parallel
    return total*2**sum(not x and y > 0 for x, y in zip(signed, half))


def open_solution(sides, t=1, u=1, marked=True):
    options = tuple(plans(sides, t, u, marked))
    if not options:
        return None
    return Result(itinerary(*options[0]), sum(tour_count(*plan) for plan in options))


def mat_solution(sides, width, t=1, u=1, marked=True):
    """Independent BFS of the finite physical pose graph, intended for small mats."""
    aim = target(sides, t, u)
    if width < sides[2]:
        return None
    # All footprint tests have integer left sides. Avoid fractions in the search.
    width = int(width)
    queue = deque([HOME])
    records = {HOME: ("", 1)}
    winning, count = None, 0
    while queue:
        state = queue.popleft()
        word, paths = records[state]
        if winning is not None and len(word) > len(winning):
            break
        frame, xy = state
        if xy == aim and (frame if marked else tuple(map(abs, frame))) == HOME[0]:
            winning = word if winning is None else winning
            count += paths
        if winning is not None:
            continue
        for letter, pose, delta, widths in commands(sides, frame):
            pos = tuple(x+y for x, y in zip(xy, delta))
            if any(abs(x)+w > width for x, w in zip(pos, widths)):
                continue
            other = (pose, pos)
            if other not in records:
                queue.append(other)
                records[other] = (word+letter, paths)
            else:
                prior, n = records[other]
                if len(prior) == len(word)+1:
                    records[other] = (prior, n+paths)
    return None if winning is None else Result(winning, count)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sides", nargs=3, type=int, default=(1, 2, 3))
    parser.add_argument("--target", nargs=2, type=int, default=(1, 1))
    parser.add_argument("--unmarked", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--open", action="store_true")
    group.add_argument("--mat", type=Fraction, default=Fraction(29, 2))
    args = parser.parse_args()
    sides, (t, u) = tuple(args.sides), args.target
    try:
        r, s, d = geometry(sides)
    except ValueError as exc:
        parser.error(str(exc))
    print("A moves", (d*t, d*u), "B moves", (-d*t, -d*u), "C returns home")
    if args.open:
        if (r+s)*(abs(t)+abs(u)) > 500:
            parser.error("limit the generated script to 2000 tips plus connectors")
        result = open_solution(sides, t, u, not args.unmarked)
    else:
        if not 0 < args.mat <= 16:
            parser.error("mat search is for small examples up to 16 units, or use --open")
        result = mat_solution(sides, args.mat, t, u, not args.unmarked)
    if result is None:
        print("Impossible under the selected rules")
    else:
        print("Minimum tips", len(result.word))
        print("Shortest scripts", result.count)
        print("One script", result.word)
        print("Mat required for that script", minimum_mat(sides, result.word))


if __name__ == "__main__":
    main()

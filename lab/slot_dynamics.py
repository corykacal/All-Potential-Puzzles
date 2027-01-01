"""A four-opening gate with parabolic memory and a reset through C."""
from argparse import ArgumentParser
from fractions import Fraction as F
import json


RESET = F(17, 2)


def level(j):
    """Optimal parabolic output at pair index j, counted from zero."""
    if j < 0:
        raise ValueError("Negative pair index")
    return F(1, 1 << (6 * (1 << j) - 4))


def minimum(r):
    """Exact price of (ABCD)^r A. Its denominator alone has 6*4**r - 4 bits."""
    if r < 0:
        raise ValueError("Negative lap count")
    return 12*r + 15 + sum(level(j) for j in range(2*r)) + 2*level(2*r)


def coordinate(letter, w, z):
    if not (0 <= w <= 1 and 0 <= z <= 1):
        raise ValueError("Expected local coordinates in [0,1]")
    if letter in ("A", "C"):
        if 4*z < w*w:
            raise ValueError("Outside parabolic opening")
    elif letter in ("B", "D"):
        if 2*z > w:
            raise ValueError("Outside triangular opening")
    else:
        raise ValueError("Unknown opening")
    return {"A": (4-w, 3+z), "B": (1+z, 3+w),
            "C": (1+w, 2-z), "D": (4-z, 2-w)}[letter]


def samples(r, cutoff=None):
    """Emit ideal local poses or truncate by setting the cutoff pair's exit to zero."""
    if r < 0 or (cutoff is not None and cutoff < 0):
        raise ValueError("Expected nonnegative laps and cutoff")
    w = F(1)
    for j in range(2*r+1):
        z = w*w/4
        yield "AC"[j % 2], w, z
        if j < 2*r:
            w = F(0) if cutoff is not None and j >= cutoff else z/2
            yield "BD"[j % 2], z, w


def route(blocks, cutoff=None):
    """C between blocks is a reset. Price the actual sampled coordinates."""
    blocks = tuple(blocks)
    if not blocks:
        raise ValueError("Specify at least one block")
    points, record = [(0, 0)], []
    for i, laps in enumerate(blocks):
        if i:
            points.append(coordinate("C", 1, F(1, 4)))
            record.append("C")
        for letter, w, z in samples(laps, cutoff):
            points.append(coordinate(letter, w, z))
            record.append(letter)
    points.append((0, 0))
    travel = sum(abs(a-b) for x, y in zip(points, points[1:]) for a, b in zip(x, y))
    return dict(record="".join(record), poses=tuple(points[1:-1]),
                price=len(record)+2+travel)


def challenge(r, error=0):
    """Compare two blocks with equal lap totals. Keep repetitions compressed."""
    error = F(error)
    if r < 1 or error < 0:
        raise ValueError("Expected at least one lap and nonnegative error")
    balanced = 2*minimum(r) - RESET
    uneven = minimum(r-1) + minimum(r+1) - RESET
    gap = uneven - balanced
    copies = (2*error) // gap + 1
    return dict(blocks=((r, r), (r-1, r+1)), match_through=4*r-2,
                single_gap=gap, copies=copies, total_gap=gap*copies,
                midpoint=RESET + copies*((balanced+uneven)/2-RESET))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--blocks", nargs="+", type=int, default=[1, 1])
    mode.add_argument("--challenge", type=int, metavar="LAPS")
    parser.add_argument("--error", type=F, default=F(0))
    parser.add_argument("--cutoff", type=int)
    args = parser.parse_args()
    if args.challenge is not None:
        if not 1 <= args.challenge <= 4:
            parser.error("Exact decimal display supports challenge levels 1 to 4")
        output = challenge(args.challenge, args.error)
    else:
        if min(args.blocks) < 0 or max(args.blocks) > 5:
            parser.error("Exact decimal display supports blocks of 0 to 5 laps")
        output = route(args.blocks, args.cutoff)
    print(json.dumps(output, default=str))

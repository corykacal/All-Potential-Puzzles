"""Report an automatically driven seven-handle linkage pose in millimeters.

Supply handle positions in numeric order with the gate last. Select
a parity or one of the seven hidden boards H, 456, 465, 546, 564, 645, 654.
All legality decisions use rational arithmetic. Rod angles and the other
JSON display fields are rounded to floating point only after evaluation.
"""
import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import atan2, degrees, hypot

if __package__:
    from .face_gate import tight
else:
    from face_gate import tight


def height(t):
    u = min(Fraction(1), max(Fraction(0), Fraction(t)/11))
    return 8*u*u*(3-2*u)


def tests_for(board):
    if board in (0, 1):
        bad = tight(2, board)["forbidden"]
        if any(len(row) != 4 or row[-1] != 7 for row in bad):
            raise ValueError("Unexpected parity stop profile.")
        return sorted(tuple(row) for row in bad)
    old, new = {1, 2, 3}, {4, 5, 6}
    allowed = {frozenset(t) for t in combinations(range(1, 7), 3)
               if len(old.intersection(t)) in (0, 2)}
    if board != "H":
        if not isinstance(board, str) or sorted(board) != list("456"):
            raise ValueError("Select 0, 1, H or a permutation of 456.")
        allowed.remove(frozenset(new))
        allowed.add(frozenset(old))
        for i, j in enumerate(map(int, board), 1):
            gone = frozenset((old - {i}) | {j})
            allowed.remove(gone)
            allowed.add(frozenset(range(1, 7)) - gone)
    if any(all(frozenset(t) in allowed for t in combinations(f, 3))
           for f in combinations(range(1, 7), 4)):
        raise ValueError("A four-number group needs a separate stop.")
    return [t + (7,) for t in combinations(range(1, 7), 3) if frozenset(t) not in allowed]


def terminal(lanes, profile, z, stop):
    """Pair neighboring input pins in each layer. Lane 8 is fixed at zero."""
    pins = [(Fraction(24*(i-1)), profile[i-1]) for i in lanes]
    rods = []
    level = 0
    while len(pins) > 1:
        outputs = []
        for (xl, yl), (xr, yr) in zip(pins[::2], pins[1::2]):
            x, y = (xl+xr)/2, (yl+yr)/2
            half = (xr-xl)/2
            rods.append(dict(x=float(x), y=float(y), z=z+3+6*level,
                             half_span=float(half), angle_deg=degrees(atan2(yr-yl, xr-xl)),
                             slot_travel=hypot(half, (yr-yl)/2)-float(half)))
            outputs.append((x, y))
        pins = outputs
        level += 1
    y = pins[0][1]
    return dict(inputs=list(lanes), feed_z=z, terminal_z=z+6*level,
                stop=float(stop), height=float(y), rods=rods,
                clearance=float(stop-y), contact=y == stop, legal=y <= stop)


def evaluate(parity, q):
    if len(q) != 7:
        raise ValueError("Supply six switch positions and a gate position.")
    q = [Fraction(str(t)) for t in q]
    if any(t < 0 or t > 24 for t in q):
        raise ValueError("Use the closed interval 0 to 24 mm.")
    high = [height(t) for t in q]
    low = [height(24-t) for t in q]
    tests = [terminal(row, high, 15*i, 7) for i, row in enumerate(tests_for(parity))]
    tests.append(terminal(range(1, 9), low+[Fraction(0)], 180, Fraction(13, 2)))
    return dict(board=parity, mm=list(map(float, q)), legal=all(c["legal"] for c in tests),
                front=list(map(float, high)), rear=list(map(float, low)),
                rod_count=sum(len(c["rods"]) for c in tests), tests=tests)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("board", help="0 (even), 1 (odd), H or a permutation of 456")
    p.add_argument("q", nargs=7, help="mm, with G last")
    args = p.parse_args()
    try:
        board = int(args.board) if args.board in ("0", "1") else args.board
        print(json.dumps(evaluate(board, args.q), separators=(",", ":")))
    except (ValueError, ZeroDivisionError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()

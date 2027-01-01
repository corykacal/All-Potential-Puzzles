"""Three-slider phase puzzle. Solve the full choice set or any prescribed string."""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import lcm
import json


def dial(value):
    value = F(value)
    if not F(3, 2) <= value <= 3:
        raise ValueError("The dial must be between 3/2 and 3")
    return value


def orient(i, a, b, h):
    """Rotate local input, output and high slider into world coordinates."""
    return ((b, h, a), (a, b, h), (h, a, b))[i % 3]


def slot(letter, phase, kappa=2):
    """Return the physical halfspaces (world coefficients, bound) for a slot."""
    kappa = dial(kappa)
    pivot = 6 / kappa
    lo, hi = (pivot if letter == "D" else 1), (pivot if letter == "U" else 6)
    rows = [((-1, 0, 0), -lo), ((1, 0, 0), hi), ((0, -1, 0), -1), ((0, 1, 0), 6)]
    if letter in ("U", "D"):
        free, constant = (-1, -1, 2), 16
        signal, target = (-kappa if letter == "U" else -kappa/6, 1, 0), 0
    elif letter == "S" and phase % 3 == 0:
        free, constant = (0, 1, 2), F(163, 10)
        signal, target = (0, 1, 0), 2
    elif letter == "F" and phase % 3 == 1:
        free, constant = (1, 0, 2), F(163, 10)
        signal, target = (1, 0, 0), 3
    else:
        raise ValueError("Invalid slot or phase")
    rows += [(free, constant+F(1, 4)), (tuple(-x for x in free), -constant)]
    for sign in (-1, 1):
        rows.append((tuple(sign*x-y for x, y in zip(signal, free)), sign*target-constant))
    return [(orient(phase, *r), d) for r, d in rows]


def geometry(kappa=2):
    labels = [("S", 0), ("F", 1)] + [(c, i) for c in "UD" for i in range(3)]
    return {c+str(i): slot(c, i, kappa) for c, i in labels}


def orbit(limit, kappa):
    """All anchors and their forward/backward rotations up to the horizon."""
    grid = {F(1), F(6)}
    for start in (F(1), F(2), F(3)):
        a = b = start
        grid.add(start)
        for _ in range(limit):
            a *= kappa
            b /= kappa
            if a >= 6:
                a /= 6
            if b < 1:
                b *= 6
            grid.update((a, b))
    return sorted(grid)


def scaled_arcs(limit, kappa):
    inputs = orbit(limit, kappa)
    arcs = []
    for j, x in enumerate(inputs):
        if x*kappa <= 6:
            arcs.append((x*kappa, j, "U"))
        if x*kappa >= 6:
            arcs.append((x*kappa/6, j, "D"))
    scale = lcm(*(x.denominator for x in inputs), *(y.denominator for y, _, _ in arcs))
    nodes = [int(x*scale) for x in inputs]
    edges = sorted((int(y*scale), j, c) for y, j, c in arcs)
    return scale, nodes, edges


def sweep(nodes, edges, prices):
    """Lower envelope of prices[j] + |y-x| over the possible (y,j) edges."""
    best = [None]*len(nodes)
    for direction in (1, -1):
        k = 0 if direction == 1 else len(edges)-1
        candidate = None
        for i in (range(len(nodes)) if direction == 1 else reversed(range(len(nodes)))):
            x = nodes[i]
            while 0 <= k < len(edges) and direction*(edges[k][0]-x) <= 0:
                y, j, c = edges[k]
                arc = (prices[j]-direction*y, j, c)
                if candidate is None or arc < candidate:
                    candidate = arc
                k += direction
            if candidate is not None:
                value, j, c = candidate
                via = (value+direction*x, j, c)
                if best[i] is None or via < best[i]:
                    best[i] = via
    return best


def baseline(m):
    return 17*(m+2) + F(13, 5)


def solve(m=3, kappa=2, choices=None, *, survey=False):
    """For m = 3 modulo 6, compute an exact optimum or a list of surcharges."""
    kappa = dial(kappa)
    if m <= 0 or m % 6 != 3:
        raise ValueError("Use a positive count congruent to 3 modulo 6")
    if choices is not None and (len(choices) != m or set(choices) - set("UD")):
        raise ValueError("Supply one U or D for each round")
    scale, nodes, edges = scaled_arcs(m, kappa)
    sink = nodes.index(3*scale)
    prices = [abs(x-2*scale) for x in nodes]
    history, fees = [], []
    for i in range(m):
        allowed = edges if choices is None else [e for e in edges if e[2] == choices[i]]
        stage = sweep(nodes, allowed, prices)
        prices = [v[0] for v in stage]
        if survey:
            if i % 6 == 2:
                fees.append(F(prices[sink], scale))
        else:
            history.append(stage)
    if survey:
        return fees
    moves = []
    j = sink
    for step in reversed(history):
        _, j, letter = step[j]
        a = F(nodes[j], scale)
        b = a*kappa if letter == "U" else a*kappa/6
        moves.append((letter, a, b, (16+a+b)/2))
    moves.reverse()
    start = ("S", F(2), F(2), F(143, 20))
    finish = ("F", F(3), F(3), F(133, 20))
    poses, labels = [], []
    for i, (c, a, b, h) in enumerate([start, *moves, finish]):
        pose = orient(i, a, b, h)
        for row, cap in slot(c, i, kappa):
            if sum(x*y for x, y in zip(row, pose)) > cap:
                raise ArithmeticError("Infeasible transfer")
        poses.append(pose)
        labels.append(c+str(i % 3))
    zero = (0, 0, 0)
    path = [zero, *poses, zero]
    travel = sum(abs(x-y) for p, q in zip(path, path[1:]) for x, y in zip(p, q))
    price = m+4+travel
    fee = F(prices[sink], scale)
    if price != baseline(m)+fee:
        raise ArithmeticError("Travel and transfer recurrence disagree")
    return dict(labels=labels, poses=poses, fee=fee, price=price,
                cap=17*(m+2)+3, win=fee <= F(2, 5))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--dial", type=F, default=F(2))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--choices")
    mode.add_argument("--geometry", action="store_true")
    mode.add_argument("--survey", type=int, metavar="COUNT")
    args = parser.parse_args()
    if args.geometry:
        out = geometry(args.dial)
    elif args.survey is not None:
        fees = solve(6*args.survey-3, args.dial, survey=True)
        results = [x <= F(2, 5) for x in fees]
        first = next((6*i+3 for i, win in enumerate(results) if win != (i % 2 == 0)), None)
        out = dict(challenges=len(fees), wins=sum(results), first_break_rounds=first,
                   minimum=float(min(fees)), maximum=float(max(fees)))
    else:
        out = solve(args.rounds, args.dial, args.choices)
    print(json.dumps(out, default=str))

"""Turn a list of rules into a box of plates and rods.

A puzzle has pieces that are in or out. A rule names at most three pieces, for example
"1 in or 2 out or 4 in", and asks for at least one of its choices. A move changes one piece
and has to keep every rule. The theorem `rules_box` of proofs/PlatesOnRods.lean gives a box
of solid parts for every such list, with one plate for each piece and one rod for each rule.

Proved in Lean: the solids of `proof_box` play exactly the puzzle of the rules when every part
slides by whole cells and never turns.
Checked here: `differences` lists every arrangement of a box cell by cell and compares the
moves of the plates with the moves of the rules. It uses no knowledge about the construction.
Unfinished: handles, pegs for the halves, gaps and STL files are still missing. Next step: add
them and compare the changed box with the rules in the same way.
Nothing has been printed.

    py -3 -B lab/rod_box.py "1 in or 2 out or 3 in" "2 in or 3 out"
"""
import argparse
import re
from collections import namedtuple
from itertools import combinations, product

# hollow: the free cells. size: lowest and highest cell of the outside. parts: name -> cells.
Box = namedtuple("Box", "hollow size parts")


# ---------------------------------------------------------------- rules

def read_rule(text):
    """"1 in or 2 out" becomes ((0, False), (1, True)). Out is the position `true` of the proof."""
    rule = []
    for part in re.split(r"\s+or\s+", text.strip().lower()):
        word = re.fullmatch(r"(\d+)\s+(in|out)", part)
        if not word or word[1] == "0":
            raise ValueError(f'Write a rule like "1 in or 2 out or 4 in", not "{text}"')
        rule.append((int(word[1]) - 1, word[2] == "out"))
    return tuple(rule)


def write_rule(rule):
    return " or ".join(f"{i + 1} {'out' if b else 'in'}" for i, b in rule)


def legal_positions(n, rules):
    return {p for p in product((False, True), repeat=n)
            if all(any(p[i] == b for i, b in rule) for rule in rules)}


def flip(position, i):
    return position[:i] + (not position[i],) + position[i + 1:]


# ---------------------------------------------------------------- the solids of the proof

def proof_box(n, rules):
    """`Plan.hollow`, `Plan.rod` and `Plan.plate` of proofs/PlatesOnRods.lean, cell by cell.

    A cell is (x, y, z). Rods run along y and z points up. Plate i fills layer 3i+1 when its
    piece is in and layer 3i+2 when it is out.
    """
    m = len(rules)
    if any(len(c) > 3 or any(not 0 <= i < n for i, _ in c) for c in rules):
        raise ValueError("A rule names at most three of the pieces.")

    def arm(r, y):
        c = rules[r]
        sharp = not any((i, not b) in c for i, b in c)
        return sharp and any(y == 3 * i + (1 if b else 2) for i, b in c)

    def stop(r, k, i):
        long = rules[r] * 3
        return k < len(long) and long[k][0] == i

    def window(x, z):
        return 0 <= x < 8 * m and 2 <= x % 8 <= 3 and 0 <= z <= 1

    def hollow(x, y, z):
        return (0 <= y < 3 * n and y % 3 != 0 and -1 - y // 3 <= x <= 8 * m
                and -1 <= z <= 3 + n - y // 3
                or 0 <= y <= 3 * n and y % 3 == 0 and window(x, z)
                or y in (-1, 3 * n + 1) and 0 <= x < 8 * m and 2 <= x % 8 <= 5 and 0 <= z <= 1
                or y <= -2 and -1 - x // 8 <= y and window(x, z)
                or 3 * n + 2 <= y <= 3 * n + m - x // 8 and window(x, z))

    def rod(r, x, y, z):
        a = x - 8 * r
        return z == 0 and (a == 2 and -1 - r <= y <= 3 * n + m - r
                           or y in (-1, 3 * n + 1) and a in (3, 4)
                           or arm(r, y) and a in (0, 1, 3, 4)
                           or not rules[r] and y == -1 and a in (5, 6))

    def plate(i, x, y, z):
        r, a = divmod(x, 8)
        inside = 0 <= x < 8 * m
        return (y == 3 * i + 1 and -1 - i <= x <= 8 * m and -1 <= z <= 3 + n - i
                and (not inside or z == -1 or z >= 2 or a >= 6
                     or (a <= 1 or a >= 4) and not any(stop(r, k, i) for k in range(3))
                     or a == 0 and z == 0 and stop(r, 0, i)
                     or a == 5 and z == 0 and stop(r, 1, i)
                     or a in (0, 5) and z == 1 and stop(r, 2, i)))

    size = (-1 - n, -1 - m, -2), (8 * m + 1, 3 * n + m + 1, n + 4)
    cells = list(product(*(range(a, b + 1) for a, b in zip(*size))))
    parts = {f"plate {i + 1}": frozenset(c for c in cells if plate(i, *c)) for i in range(n)}
    parts.update((f"rod {r + 1}", frozenset(c for c in cells if rod(r, *c))) for r in range(m))
    return Box(frozenset(c for c in cells if hollow(*c)), size, parts)


# ---------------------------------------------------------------- the comparison

def places(shape, hollow):
    """Every shift, near or far, that keeps the part inside the hollow."""
    shape = sorted(shape)
    first = shape[0]
    found = []
    for cell in hollow:
        dx, dy, dz = (a - b for a, b in zip(cell, first))
        if all((x + dx, y + dy, z + dz) in hollow for x, y, z in shape):
            found.append((dx, dy, dz))
    return sorted(found)


def differences(box, n, rules):
    """List every arrangement of the box and compare its play with the rules.

    Returns the differences in words. An empty list means: the plates show exactly the legal
    positions, the rods can always be rearranged while the plates rest, and one plate can slide
    exactly when the move is legal. Groups of parts that slide together are tried as well.
    """
    names = [f"plate {i + 1}" for i in range(n)]
    names += [name for name in box.parts if name not in names]
    spots = [places(box.parts[name], box.hollow) for name in names]
    bit = {cell: 1 << k for k, cell in enumerate(sorted(box.hollow))}
    mask = [[sum(bit[x + dx, y + dy, z + dz] for x, y, z in box.parts[name])
             for dx, dy, dz in spot] for name, spot in zip(names, spots)]
    wrong = [f"{names[i]} can stand at {d}" for i in range(n) for d in spots[i]
             if d not in ((0, 0, 0), (0, 1, 0))]
    if wrong:
        return wrong

    fits = [((), 0)]
    for options in mask:
        fits = [(a + (k,), used | m) for a, used in fits
                for k, m in enumerate(options) if not used & m]
    fits = {a for a, _ in fits}
    reading = {a: tuple(spots[i][a[i]][1] == 1 for i in range(n)) for a in fits}
    legal = legal_positions(n, rules)
    shown = set(reading.values())
    wrong = [f"the box shows the illegal position {show(p)}" for p in sorted(shown - legal)]
    wrong += [f"the box cannot show the legal position {show(p)}" for p in sorted(legal - shown)]

    # ahead[p][k][axis]: the place one cell further along the axis
    ahead = [[[spot.index(e) if (e := tuple(c + (j == axis) for j, c in enumerate(d))) in spot
               else None for axis in range(3)] for d in spot] for spot in spots]

    def push(a, group, axis):
        return tuple(ahead[p][k][axis] if p in group else k for p, k in enumerate(a))

    slides, links = set(), {a: [] for a in fits}
    for a in fits:
        for axis in range(3):
            free = [p for p, k in enumerate(a) if ahead[p][k][axis] is not None]
            for count in range(1, len(free) + 1):
                for group in combinations(free, count):
                    b = push(a, group, axis)
                    if b not in fits:
                        continue
                    if count == 1 and group[0] >= n:
                        links[a].append(b)
                        links[b].append(a)
                    elif reading[a] != reading[b]:
                        slides.add((reading[a], reading[b], count == 1))

    seen, groups = set(), {}
    for a in sorted(fits):
        if a in seen:
            continue
        groups[reading[a]] = groups.get(reading[a], 0) + 1
        todo = [a]
        seen.add(a)
        while todo:
            for b in links[todo.pop()]:
                if b not in seen:
                    seen.add(b)
                    todo.append(b)
    wrong += [f"the rods are stuck in {k} separate groups at {show(p)}"
              for p, k in sorted(groups.items()) if k > 1]

    single = {(x, y) for x, y, alone in slides if alone}
    for x in sorted(legal):
        for i in range(n):
            y = flip(x, i)
            if y in legal and not x[i] and (x, y) not in single:
                wrong.append(f"the move from {show(x)} to {show(y)} is missing")
    for x, y, alone in sorted(slides):
        if not by_steps(x, y, legal):
            wrong.append(f"the box moves from {show(x)} to {show(y)} against the rules")
    return wrong


def by_steps(x, y, legal):
    """Can the pieces that differ be changed one after the other, each move being legal?"""
    if x not in legal or y not in legal:
        return False
    return x == y or any(x[i] != y[i] and by_steps(flip(x, i), y, legal) for i in range(len(x)))


def show(position):
    return " ".join("out" if b else "in" for b in position)


def opens(pieces):
    """Can the pieces be lifted straight up, one after the other, in the order given?"""
    for k, piece in enumerate(pieces):
        rest = {}
        for other in pieces[k + 1:]:
            for x, y, z in other:
                rest[x, y] = max(z, rest.get((x, y), z))
        if any(rest.get((x, y), z) > z for x, y, z in piece):
            return False
    return True


def proof_pieces(box, n):
    """The level cut of `box_opens`: lid, upper halves of the plates, rods, lower halves, tray."""
    (x0, y0, z0), (x1, y1, z1) = box.size
    wall = {c for c in product(range(x0, x1 + 1), range(y0, y1 + 1), range(z0, z1 + 1))
            if c not in box.hollow}
    plates = [box.parts[f"plate {i + 1}"] for i in range(n)]
    rods = [cells for name, cells in box.parts.items() if name.startswith("rod")]
    over = [{c for c in cells if c[2] >= 1} for cells in [wall] + plates]
    under = [{c for c in cells if c[2] <= 0} for cells in plates + [wall]]
    return over + rods + under


def main():
    parser = argparse.ArgumentParser(description="Build and check a box of plates and rods.")
    parser.add_argument("rules", nargs="+", help='such as "1 in or 2 out or 3 in"')
    parser.add_argument("--pieces", type=int, default=0, help="number of pieces")
    args = parser.parse_args()
    rules = [read_rule(text) for text in args.rules]
    n = max([args.pieces] + [i + 1 for rule in rules for i, _ in rule])
    box = proof_box(n, rules)
    print(f"{n} plates and {len(rules)} rods, "
          f"{len(legal_positions(n, rules))} of {2 ** n} positions are legal")
    for line in differences(box, n, rules) or ["Every arrangement listed: same puzzle as the rules."]:
        print(line)


if __name__ == "__main__":
    main()

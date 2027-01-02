"""Cut a shape of unit cubes into interlocking parts that come off in a wanted order.

    python -B lab/apart/make_interlock.py cube:4,4,4 --parts 4 --order "A;B<A;C<B" --level 5
    python -B lab/apart/make_interlock.py shape.txt --parts 5 --order any --level 6 --one

The last letter is the core: the part that stays while the others leave. The
order is a list of rules, one for each other part, separated by semicolons.

    A         A can leave at once
    B<A       B can leave once A is gone
    D<AB|C    D can leave once A and B are both gone, or once C is gone

Rules of this kind give exactly the families in which parts leave one at a
time and a part that may leave now may also leave later (antimatroids). The
result obeys the rules exactly: nothing else can come off at any stage, and no
group of parts can leave early as a group.

A shape file has the layers of solve.py. `#` must be filled, `o` may be left
hollow, a letter fixes the cube to that part. By default every place inside
the shape may be hollow. With --level 1 and --hollow 0 the shape is filled.

make_interlock.cpp does the search. solve.py checks every result on its own.
"""
import argparse
import hashlib
import itertools
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from solve import Puzzle, bits, outline, read_layers, report, write_layers

HERE = Path(__file__).resolve().parent


def engine():
    """Compile the search once and keep it in the system's temporary folder."""
    source = HERE/"make_interlock.cpp"
    tag = hashlib.sha256(source.read_bytes()).hexdigest()[:12]
    target = Path(tempfile.gettempdir())/f"make_interlock_{tag}"
    if not target.exists():
        subprocess.run(["g++", "-O2", "-std=c++17", "-o", str(target), str(source)], check=True)
    return str(target)


def rules(text, parts):
    """The sets of parts that may be off together, as bit masks. None if any order will do."""
    if text == "any":
        return None
    if not isinstance(text, str):
        return sorted(text)
    need = {}
    for rule in text.split(";"):
        part, _, sets = rule.strip().partition("<")
        p = ord(part.strip()) - 65
        need[p] = [sum(1 << ord(c) - 65 for c in s.strip()) for s in sets.split("|")] if sets else [0]
    assert sorted(need) == list(range(parts-1)), "give one rule for every part except the core"
    family, todo = {0}, [0]
    while todo:
        gone = todo.pop()
        for p, sets in need.items():
            if not gone >> p & 1 and any(s & ~gone == 0 for s in sets) and gone | 1 << p not in family:
                family.add(gone | 1 << p)
                todo.append(gone | 1 << p)
    assert (1 << parts-1) - 1 in family, "some part can never leave under these rules"
    return sorted(family)


def shape(text):
    """A named box `cube:w,d,h` or a file. Returns {place: mark} with marks #, o or a letter."""
    if text.startswith("cube:"):
        w, d, h = map(int, text[5:].split(","))
        return {c: "#" for c in itertools.product(range(w), range(d), range(h))}
    parts, hollow = read_layers(Path(text).read_text())
    at = {c: n for n, cells in parts.items() for c in cells}
    at.update({c: "o" for c in hollow})
    return at


def request(places, parts, family, level, hollow, small, seconds, seed, outputs, cap):
    """The input of the search engine."""
    solid = set(places)
    if hollow and "o" not in places.values():
        _, inner = outline(sorted(solid), [])
        places = {c: "o" if c in set(inner) and m == "#" else m for c, m in places.items()}
    size = [max(c[d] for c in solid) + 1 for d in range(3)]
    marks = [places.get((x, y, z), ".") for z in range(size[2]) for y in range(size[1]) for x in range(size[0])]
    head = size + [parts, parts-1, small, hollow, cap, level, seconds, seed, outputs, len(family or [])]
    return " ".join(map(str, head + list(family or []) + marks))


def search(places, parts, order="any", level=1, hollow=0, small=4, seconds=60, seed=1, outputs=1, cap=4000):
    """Yield candidate cuts as (parts, hollow places), each better than the one before or good enough."""
    family = rules(order, parts)
    ask = request(places, parts, family, level, hollow, small, seconds, seed, outputs, cap)
    with subprocess.Popen([engine()], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as run:
        run.stdin.write(ask)
        run.stdin.close()
        block = None
        for line in run.stdout:
            if line.startswith("RESULT"):
                block, head = [], dict(re.findall(r"(\w+)=([\d.]+)", line))
            elif line.strip() == "END":
                yield (*read_layers("".join(block)), head)
            else:
                block.append(line)


def check(parts, order):
    """Ask the independent solver whether the sets that can be off are exactly the wanted ones."""
    P, family = Puzzle(parts), rules(order, len(parts))
    if family is None:
        return P.separable()
    core = 1 << len(parts)-1
    for gone in family:                       # no group may leave unless each of its parts may leave alone
        T = P.full ^ gone
        for g in P.exits(T)[1] if T & (T-1) else ():
            if not g & core and not all(gone | 1 << p in family for p in bits(g)):
                return False
    return P.family(len(parts)-1) == set(family)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("shape")
    ap.add_argument("--parts", type=int, default=4)
    ap.add_argument("--order", default="any")
    ap.add_argument("--level", type=int, default=1, help="wanted moves until the first part is off")
    ap.add_argument("--hollow", type=int, help="most hollow places, by default all inner ones for level 2 and more")
    ap.add_argument("--small", type=int, default=4, help="least number of cubes in a part")
    ap.add_argument("--one", action="store_true", help="only accept a cut with one solution")
    ap.add_argument("--seconds", type=float, default=60)
    ap.add_argument("--seed", type=int, default=1)
    args = ap.parse_args()
    hollow = args.hollow if args.hollow is not None else 0 if args.level < 2 else 10**6
    best = None
    for parts, empty, head in search(shape(args.shape), args.parts, args.order, args.level, hollow, args.small,
                                     args.seconds, args.seed, 200 if args.one else 1):
        assert check(parts, args.order), "the two programs disagree"
        got = report(parts, empty, core=max(parts), count_assemblies=args.one)
        if args.one and got["solutions"] != 1:
            continue
        best = parts, empty, got
        if got["first_level"] >= args.level:
            break
    if not best:
        sys.exit("nothing found in the given time")
    print(write_layers(*best[:2]))
    print(json.dumps(best[2], indent=1))


if __name__ == "__main__":
    main()

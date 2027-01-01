"""Independent fold counter for Shape Snake. SAT with blocking clauses; shares no code with search.cpp.

  python verify_folds.py [catalog.json] [--id ID] [--jobs N]

Variable x[i,c] says cube i sits in cell c. Each cube has one cell and each cell one cube,
neighbouring cubes sit in touching cells, and the two links at cube i are in line exactly when
turns[i] is "S". Every model found is blocked with all its images under the solid's symmetries
(and its reversal when the string is a palindrome). The count is complete when the solver
returns UNSAT, so each claimed number is a proof of both "exists" and "no more".
"""
import itertools, json, sys, time
from multiprocessing import Pool
from pysat.solvers import Solver


def symmetries(cells):
    """(permutation, is_rotation) for every isometry of the cell set."""
    index = {c: i for i, c in enumerate(cells)}
    low = [min(c[k] for c in cells) for k in range(3)]
    out = []
    for perm in itertools.permutations(range(3)):
        parity = sum(perm[a] > perm[b] for a in range(3) for b in range(a + 1, 3))
        for signs in itertools.product((1, -1), repeat=3):
            q = [tuple(signs[k] * c[perm[k]] for k in range(3)) for c in cells]
            shift = [low[k] - min(c[k] for c in q) for k in range(3)]
            q = [tuple(c[k] + shift[k] for k in range(3)) for c in q]
            if all(c in index for c in q):
                out.append(([index[c] for c in q], (-1) ** parity * signs[0] * signs[1] * signs[2] == 1))
    return out


def count(cells, turns, limit=10**9, solver="cadical153"):
    """(classes under rotations and reflections, classes under rotations only, folds, finished)"""
    cells = sorted(map(tuple, cells))
    n = len(cells)
    assert len(set(cells)) == n == len(turns), "one cube per cell"
    index = {c: i for i, c in enumerate(cells)}
    x = lambda i, c: i * n + c + 1
    step = lambda a, b: tuple(b[k] - a[k] for k in range(3))
    near = [[index[q] for q in (tuple(c[k] + s * (k == a) for k in range(3))
             for a in range(3) for s in (1, -1)) if q in index] for c in cells]
    sat = Solver(name=solver)
    for i in range(n):
        sat.add_clause([x(i, c) for c in range(n)])
        sat.add_clause([x(c, i) for c in range(n)])
        for a, b in itertools.combinations(range(n), 2):
            sat.add_clause([-x(i, a), -x(i, b)])
            sat.add_clause([-x(a, i), -x(b, i)])
    for i in range(n):
        for c in range(n):
            for j in (i - 1, i + 1):
                if 0 <= j < n:
                    sat.add_clause([-x(i, c)] + [x(j, q) for q in near[c]])
    for i in range(1, n - 1):
        for c in range(n):
            for a in near[c]:
                ahead = index.get(tuple(2 * cells[c][k] - cells[a][k] for k in range(3)))
                head = [-x(i - 1, a), -x(i, c)]
                if turns[i] == "S":
                    sat.add_clause(head + ([x(i + 1, ahead)] if ahead is not None else []))
                elif ahead is not None:
                    sat.add_clause(head + [-x(i + 1, ahead)])
    group, palindrome = symmetries(cells), turns == turns[::-1]
    full, rotation, folds, finished = 0, 0, [], False
    while True:
        if not sat.solve():
            finished = True
            break
        if full >= limit:
            break
        model = sat.get_model()
        path = [next(c for c in range(n) if model[x(i, c) - 1] > 0) for i in range(n)]
        for i in range(1, n - 1):        # re-read the bends from the cells themselves
            a, b = step(cells[path[i - 1]], cells[path[i]]), step(cells[path[i]], cells[path[i + 1]])
            assert sum(map(abs, a)) == sum(map(abs, b)) == 1 and (a == b) == (turns[i] == "S")
        images, proper = set(), set()
        for g, rot in group:
            q = tuple(g[c] for c in path)
            for r in ((q, q[::-1]) if palindrome else (q,)):
                images.add(r)
                if rot:
                    proper.add(r)
        for q in images:
            sat.add_clause([-x(i, c) for i, c in enumerate(q)])
        full += 1
        rotation += len(images) // len(proper)
        folds.append([cells[c] for c in path])
    sat.delete()
    return full, rotation, folds, finished


def check(job):
    entry, label, path, want, want_rot = job
    t, bad = time.time(), []
    cells = sorted(map(tuple, path))
    bends = "E" + "".join("S" if all(path[i + 1][k] + path[i - 1][k] == 2 * path[i][k] for k in range(3))
                          else "C" for i in range(1, len(path) - 1)) + "E"
    links = all(sum(abs(a - b) for a, b in zip(p, q)) == 1 for p, q in zip(path, path[1:]))
    if not links or bends != entry["turns"] or len(set(cells)) != len(path):
        bad.append("stored fold does not match the turns")
    got = count(cells, entry["turns"], limit=want + 1) if not bad else (0, 0, [], False)
    if not bad and (got[0] != want or got[1] != want_rot or not got[3]):
        bad.append("claimed %d/%d, counted %d/%d%s" % (want, want_rot, got[0], got[1], "" if got[3] else "+"))
    return entry["id"], label, got[0], got[1], time.time() - t, bad


def main():
    args = sys.argv[1:]
    def option(name, default):
        if name in args:
            i = args.index(name); v = args[i + 1]; del args[i:i + 2]; return v
        return default
    only, jobs = option("--id", None), int(option("--jobs", "1"))
    import os
    file = args[0] if args else os.path.join(os.path.dirname(os.path.abspath(__file__)), "catalog.json")
    work = []
    for e in json.load(open(file)):
        if only and e["id"] != only:
            continue
        work.append((e, "target", e["target"], e["targetFolds"], e["targetFoldsRot"]))
        work.append((e, "brick", e["brick"], e["brickFolds"], e["brickFoldsRot"]))
        for s in e.get("also", []):
            work.append((e, s["shape"], s["fold"], s["folds"], s["foldsRot"]))
    failed = 0
    with Pool(jobs) as pool:
        for name, label, a, b, t, bad in pool.imap(check, work):
            failed += bool(bad)
            print("%-4s %-18s %-10s folds %d, rotations only %d  %.1fs %s" % ("FAIL" if bad else "ok", name, label, a, b, t, "; ".join(bad)), flush=True)
    print("%d checks, %d failed" % (len(work), failed))
    return 1 if failed or not work else 0


if __name__ == "__main__":
    sys.exit(main())

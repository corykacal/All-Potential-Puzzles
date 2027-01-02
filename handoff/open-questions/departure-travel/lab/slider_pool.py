"""Finite systems of readers and bounds, tested only in pairs (shared_bounds.md).

Four readers (side, output) show two outputs. Output 0 is x and output 1 is y. Each
reader pauses at single moments of its own output. A pattern says which bounds open
during a pause of each reader, in which order and in which direction. Places of
bounds are integers. Even places are rest places of settings, odd places are open.
"""
import random

READERS = [(s, o) for s in (0, 1) for o in (0, 1)]
# bounds: own bound of each reader 0..3, then one shared bound per side 4, 5
TEN = {(s, o): [(2*s + o, o == 0), (4 + s, o == 1)] for s, o in READERS}


def poses(system, pattern):
    """All intended poses (pin, x, y, four readers, bounds...), finely sampled."""
    nb = 1 + max(b for row in pattern.values() for b, _ in row)
    out = []
    for z in system:
        for t, (cx, cy, x, y) in enumerate(z["moments"]):
            cls = (cx, cy)
            rest = [z["home"], x, y] + [z["code"][r, cls[r[1]]][0] for r in READERS]
            rest += [z["home"]]*nb
            out.append(tuple(rest))
            if t not in z["pause"]:
                continue
            r, ends = z["pause"][t]
            i = 3 + READERS.index(r)
            lo, hi = z["code"][r, cls[r[1]]]
            for code in (lo, hi):
                p = list(rest)
                p[i] = code
                for b, up in pattern[r]:
                    step = 1 if up else -1
                    for v in range(z["home"], ends[b] + step, step):
                        p[7 + b] = v
                        out.append(tuple(p))
            for code in range(lo, hi + 1):
                p[i] = code
                out.append(tuple(p))
    return out


def obeys_rules(system, pattern):
    """The conditions on pauses, codes and readings used by the soundness proof."""
    if len({z["home"] for z in system}) < len(system):
        return False
    seen, shown = {}, {(s, o): set() for s, o in READERS}
    for n, z in enumerate(system):
        for (r, c), pair in z["code"].items():
            for v in set(pair):
                if seen.setdefault((r, v), (n, c)) != (n, c):
                    return False
        for o in (0, 1):
            if len({(m[o], m[2 + o]) for m in z["moments"]}) != len({m[o] for m in z["moments"]}):
                return False
        for t, (r, ends) in z["pause"].items():
            c = z["moments"][t][r[1]]
            if sum(m[r[1]] == c for m in z["moments"]) != 1:
                return False
            lo, hi = z["code"][r, c]
            if any(lo < v < hi for (q, d), pair in z["code"].items() if q == r for v in pair):
                return False
            shown[r].add(z["moments"][t][2 + r[1]])
            for b, up in pattern[r]:
                if ends[b] % 2 == 0 or (ends[b] > z["home"]) != up:
                    return False
    return all(not shown[0, o] & shown[1, o] for o in (0, 1))


def truth(system):
    return {(z["home"], m[2], m[3]) for z in system for m in z["moments"]}


def legal(pose, refs):
    """Every pair of entries except (x, y) occurs in an intended pose."""
    n = len(pose)
    todo = {(i, j) for i in range(n) for j in range(i) if (i, j) != (2, 1)}
    for p in refs:
        same = [i for i in range(n) if p[i] == pose[i]]
        todo -= {(i, j) for i in same for j in same if j < i}
    return not todo


def false_pose(refs, true):
    """Join all pair tests exhaustively. Return a legal pose with a wrong reading."""
    n = len(refs[0])
    near = [{} for _ in range(n)]
    for p in set(refs):
        for i in range(n):
            row = near[i].setdefault(p[i], [set() for _ in range(n)])
            for j in range(n):
                row[j].add(p[j])

    def extend(dom, val):
        if not dom:
            return tuple(val[k] for k in range(n))
        i = min(dom, key=lambda k: len(dom[k]))
        for v in dom[i]:
            new = {k: dom[k] & near[i][v][k] for k in dom if k != i}
            if all(new.values()):
                got = extend(new, {**val, i: v})
                if got:
                    return got
        return None

    for a in near[0]:
        for x in near[0][a][1]:
            for y in near[0][a][2]:
                if (a, x, y) not in true:
                    dom = {k: near[0][a][k] & near[1][x][k] & near[2][y][k] for k in range(3, n)}
                    got = all(dom.values()) and extend(dom, {0: a, 1: x, 2: y})
                    if got:
                        return got
    return None


def random_system(rng, pattern, settings, moments):
    """Random curves with plateaus and corners, random codes and excursions."""
    system = []
    for n in range(settings):
        cls = [(0, 0)]
        while len(cls) < moments:
            m = rng.choice(("x", "y", "x", "y", "xy"))
            cls.append((cls[-1][0] + ("x" in m), cls[-1][1] + ("y" in m)))
        lab = [{c[o]: rng.randrange(6) for c in cls} for o in (0, 1)]
        pause = {}
        for t in range(moments):
            free = [r for r in READERS if sum(c[r[1]] == cls[t][r[1]] for c in cls) == 1]
            if free and rng.random() < .8:
                r = rng.choice(free)
                # readings 0, 1 belong to pauses of side 0 and readings 2, 3 to side 1
                lab[r[1]][cls[t][r[1]]] = 2*r[0] + rng.randrange(2)
                pause[t] = r, {b: 2*rng.randrange(n, settings) + 1 if up
                               else 2*rng.randrange(n + 1) - 1 for b, up in pattern[r]}
        system.append(dict(home=2*n, pause=pause, code={},
                           moments=[(c, d, lab[0][c], lab[1][d]) for c, d in cls]))
    for r in READERS:
        todo = []
        for z in system:
            cut = {z["moments"][t][r[1]] for t, (q, _) in z["pause"].items() if q == r}
            todo.append([(z, c, c in cut) for c in sorted({m[r[1]] for m in z["moments"]})])
        # interleave at random, keeping the order of each curve
        slots = [(z, c, k) for row in todo for z, c, cut in row for k in range(1 + cut)]
        order = [id(z) for z, _, _ in slots]
        rng.shuffle(order)
        queue = {id(z): [s for s in slots if s[0] is z] for z in system}
        for place, who in enumerate(order):
            z, c, k = queue[who].pop(0)
            lo = z["code"].get((r, c), (2*place,))[0]
            z["code"][r, c] = lo, 2*place
    return system


def weak_spot(pattern):
    """A reader without a bound of its own, or one with at most one bound that stays
    shut during the pauses of the other reader of the same output."""
    use = {r: {b for b, _ in row} for r, row in pattern.items()}
    for r in READERS:
        if all(any(b in use[q] for q in READERS if q != r) for b in use[r]):
            return "no own bound", r
    for r in READERS:
        if len(use[r] - use[1 - r[0], r[1]]) < 2:
            return "one spare bound", r
    return None


def counterexample(pattern):
    """A system obeying all rules and a false legal pose, at the weak spot."""
    kind, j = weak_spot(pattern)
    o = j[1]
    k = 1 - j[0], o
    way = {r: dict(row) for r, row in pattern.items()}
    far = [(s, 1 - o) for s in (0, 1)]
    mark = 2*k[0]                      # a pause reading of k and the false reading
    fresh = iter(range(1000, 9000, 10))
    homes = {True: iter(range(-8, -800, -2)), False: iter(range(8, 800, 2))}

    def moment(t_o, t_p, lab_o, lab_p):
        pair = (t_o, t_p), (lab_o, lab_p)
        return tuple(v for two in pair for v in (two if o == 0 else two[::-1]))

    def setting(home, moments, pause, code):
        full = {}
        for r in READERS:
            for c in {m[r[1]] for m in moments}:
                n = next(fresh)
                cut = any(q == r and moments[t][r[1]] == c for t, (q, _) in pause.items())
                full[r, c] = code.get((r, c), (n, n + 1) if cut else (n, n))
        return dict(home=home, moments=moments, pause=pause, code=full)

    def ends(r, **fixed):
        return {b: 901 if up else -901 for b, up in way[r].items()}

    def helper(r, number, up=True):
        """Reader r pauses at the false reading and crosses `number`."""
        lab = 5 + r[0]
        m = moment(0, 0, mark, lab) if r[1] == o else moment(0, 0, mark, 2*r[0])
        code = {(r, 0): (number - 1, number + 1)} if number is not None else {}
        return setting(next(homes[up]), [m], {0: (r, ends(r))}, code)

    top = {b: 5 if up else -5 for b, up in way[k if kind == "one spare bound" else j].items()}
    if kind == "no own bound":
        b0 = setting(0, [moment(0, 0, 2*j[0], 4), moment(1, 1, mark, 5)], {0: (j, top)},
                     {(j, 0): (-3, 3), **{(r, 0): (0, 0) for r in READERS if r != j}})
        b1 = setting(2, [moment(0, 0, mark, 5)], {}, {(j, 0): (0, 0)})
        system = [b0, b1] + [helper(r, 0) for r in READERS if r != j]
        for b in way[j]:
            r = next(q for q in READERS if q != j and b in way[q])
            system.append(helper(r, None, way[r][b]))
        pose = [0, 0, 0] + [0]*4 + [0]*(1 + max(b for w in way.values() for b in w))
        for b in top:
            pose[7 + b] = top[b]
    else:
        spare = [b for b in way[j] if b not in way[k]]
        side = 2 if not spare or way[j][spare[0]] else -2
        b0 = setting(0, [moment(0, 0, mark + 1, 4), moment(1, 0, 2*j[0], 4),
                         moment(2, 1, mark, 5)], {0: (k, top), 1: (j, ends(j))},
                     {(k, 0): (-3, 3), (j, 1): (-3, 3), **{(r, 0): (0, 0) for r in far}})
        b1 = setting(side, [moment(0, 0, mark, 5)], {0: (k, top)},
                     {(k, 0): (-2, 2), (j, 0): (0, 0)})
        system = [b0, b1] + [helper(r, 0) for r in far]
        pose = [0, 0, 0] + [0]*4 + [0]*(1 + max(b for w in way.values() for b in w))
        for b in top:
            pose[7 + b] = top[b]
        for b in spare:
            pose[7 + b] = side
    pose[1 + o], pose[2 - o] = mark, 4
    return system, tuple(pose)


def random_pattern(rng, bounds):
    row = {}
    for r in READERS:
        use = rng.sample(range(bounds), rng.randint(1, bounds))
        row[r] = [(b, rng.random() < .5) for b in use]
    return row

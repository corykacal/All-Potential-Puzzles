"""Checker for the two-register construction with lagging gates.

The construction takes a circuit C that reads two registers A and B of n bits.
Its pieces are:
  f            the flag, two rest positions 0 and 1,
  a_i, b_i     register bits, two rest positions 0 and 1,
  one gate piece for each gate of C, three rest positions in the order 0, U, 1.
A piece is either at a rest position or moving on the segment between two
neighbouring rest positions. A cell of the product of the tracks is a choice,
for each piece, of a rest position or of a segment. The motion space X is the
set of allowed cells. The rules are closed, so X is a cubical complex.

Rules.
  gate:  a gate away from U (at a value or moving between U and a value) needs
         each input to rest at a value (a register bit at rest, or a gate resting
         at 0 or 1), and the gate operation of the input values is that value.
  a_i moving needs f resting at 1.   b_i moving needs f resting at 0.
  f moving needs the output gate resting at 1.

Lemma checked here (general circuit): X is homotopy equivalent to the graph
Gamma_C whose points are (0,p) and (1,q) for codes p,q, with one edge from
(0,p) to (1,q) whenever C(p,q) = 1. The map sends a resting configuration with
f at 0 to (0,A) and with f at 1 to (1,B).

Theorem checked here (puzzle): for a symmetric step relation E on n-bit codes
and C(A,B) = [A = B] or [A < B and E(A,B)], X is homotopy equivalent to the
graph G of the puzzle, whose points are the codes and whose edges are the
pairs {p,q} with p != q and E(p,q). The shown position is A when f rests at 0
and B when f rests at 1.

Evidence computed for each instance:
  1. Betti numbers mod 2 of X, against those of the graph.
  2. A collapse certificate: elementary collapses reduce X to a graph, which
     then has the homotopy type of a wedge of circles on each component.
  3. The map on components is a bijection and each component has the same
     first Betti number as its image. The chain map to the graph is an
     isomorphism on the first homology mod 2.
Run:  python3 -B lab/loops_compact.py
"""
import itertools
import random
import sys

# Gate operations on two bits: name -> function.
OPS = {
    "AND": lambda x, y: x & y,
    "OR": lambda x, y: x | y,
    "XOR": lambda x, y: x ^ y,
    "NAND": lambda x, y: 1 - (x & y),
    "NOR": lambda x, y: 1 - (x | y),
    "XNOR": lambda x, y: 1 - (x ^ y),
    "ANDN": lambda x, y: x & (1 - y),   # x and not y
    "NOT": lambda x, y: 1 - x,          # one input, the second is ignored
    "ID": lambda x, y: x,
}

# Cell codes on a track with k rest positions: 0..2k-2. An even code 2j is
# rest position j. An odd code 2j+1 is the segment between j and j+1.
# Two-position piece: 0 = rest 0, 1 = moving, 2 = rest 1.
# Gate piece: 0 = value 0, 1 = moving 0-U, 2 = U, 3 = moving U-1, 4 = value 1.


def reg_value(c):
    return {0: 0, 2: 1}.get(c)


def gate_value(c):
    return {0: 0, 4: 1}.get(c)


class Circuit:
    """Gates in topological order. An input is ('a', i), ('b', i) or ('g', j)
    with j smaller than the index of the gate. The last gate is the output."""

    def __init__(self, n, gates):
        self.n = n
        self.gates = gates

    def evaluate(self, A, B):
        vals = []
        for op, x, y in self.gates:
            vals.append(OPS[op](self._val(x, A, B, vals), self._val(y, A, B, vals)))
        return vals

    @staticmethod
    def _val(x, A, B, vals):
        kind, i = x
        return A[i] if kind == "a" else B[i] if kind == "b" else vals[i]

    def out(self, A, B):
        return self.evaluate(A, B)[-1]

    def prune(self):
        """Keep only the gates the output depends on."""
        need = {len(self.gates) - 1}
        for j in range(len(self.gates) - 1, -1, -1):
            if j in need:
                for kind, i in self.gates[j][1:]:
                    if kind == "g":
                        need.add(i)
        keep = sorted(need)
        new = {old: k for k, old in enumerate(keep)}
        gates = []
        for j in keep:
            op, x, y = self.gates[j]
            fix = lambda z: ("g", new[z[1]]) if z[0] == "g" else z
            gates.append((op, fix(x), fix(y)))
        return Circuit(self.n, gates)


def codes(n):
    return [tuple((p >> i) & 1 for i in range(n)) for p in range(2 ** n)]


def num(bits):
    return sum(b << i for i, b in enumerate(bits))


# ----------------------------------------------------------------------------
# The cubical complex.
# A cell is a tuple: (f, a_0..a_{n-1}, b_0..b_{n-1}, gate_0..gate_{g-1}).

def build_cells(circ, variant="lag"):
    """Enumerate the allowed cells. variant 'lag' is the construction.
    variant 'b_always' drops the rule that b_i moves only while f rests at 0
    (a negative control)."""
    n, gates = circ.n, circ.gates
    g = len(gates)
    cells = []
    two = (0, 1, 2)

    for fc in two:
        a_opts = [c for c in two if c != 1 or fc == 2]
        b_opts = [c for c in two if c != 1 or fc == 0 or variant == "b_always"]
        for A in itertools.product(a_opts, repeat=n):
            for B in itertools.product(b_opts, repeat=n):
                # gates in topological order, by backtracking
                stack = [()]
                while stack:
                    part = stack.pop()
                    j = len(part)
                    if j == g:
                        if fc == 1 and part[-1] != 4:
                            continue
                        cells.append((fc,) + A + B + part)
                        continue
                    op, x, y = gates[j]
                    vx = _input(x, A, B, part)
                    vy = _input(y, A, B, part)
                    opts = [2]
                    if vx is not None and vy is not None:
                        v = OPS[op](vx, vy)
                        opts += [0, 1] if v == 0 else [3, 4]
                    for c in opts:
                        stack.append(part + (c,))
    return cells


def _input(x, A, B, part):
    kind, i = x
    if kind == "a":
        return reg_value(A[i])
    if kind == "b":
        return reg_value(B[i])
    return gate_value(part[i])


def dim(cell):
    return sum(c & 1 for c in cell)


def faces(cell):
    out = []
    for i, c in enumerate(cell):
        if c & 1:
            out.append(cell[:i] + (c - 1,) + cell[i + 1:])
            out.append(cell[:i] + (c + 1,) + cell[i + 1:])
    return out


def label(cell, n):
    """Fibre label of a resting cell: ('0', A) if f rests at 0, ('1', B) if at 1."""
    f = cell[0]
    if f == 0:
        return ("0", tuple(reg_value(c) for c in cell[1:1 + n]))
    return ("1", tuple(reg_value(c) for c in cell[1 + n:1 + 2 * n]))


# ----------------------------------------------------------------------------
# Linear algebra mod 2 with Python integers as bit vectors.

class Basis:
    def __init__(self):
        self.piv = {}

    def add(self, v):
        while v:
            low = v & -v
            w = self.piv.get(low)
            if w is None:
                self.piv[low] = v
                return True
            v ^= w
        return False

    def rank(self):
        return len(self.piv)


def betti_mod2(cells):
    index = {c: k for k, c in enumerate(cells)}
    bydim = {}
    for c in cells:
        bydim.setdefault(dim(c), []).append(c)
    top = max(bydim)
    ranks = {}
    for d in range(1, top + 1):
        B = Basis()
        for c in bydim[d]:
            v = 0
            for fc in faces(c):
                v ^= 1 << index[fc]
            B.add(v)
        ranks[d] = B.rank()
    betti = []
    for d in range(top + 1):
        betti.append(len(bydim.get(d, [])) - ranks.get(d, 0) - ranks.get(d + 1, 0))
    while len(betti) > 1 and betti[-1] == 0:
        betti.pop()
    return betti


def cofaces(cell, index, sizes):
    """The cells of the complex that have this cell as a face."""
    out = []
    for i, c in enumerate(cell):
        if not c & 1:
            for d in (c - 1, c + 1):
                if 0 <= d < sizes[i]:
                    t = cell[:i] + (d,) + cell[i + 1:]
                    k = index.get(t)
                    if k is not None:
                        out.append(k)
    return out


def collapse(cells):
    """Greedy elementary collapses: remove a face that lies in exactly one
    remaining cell, together with that cell. Returns the cells left. Each
    collapse is a deformation retraction, so the result has the homotopy
    type of the complex."""
    index = {c: k for k, c in enumerate(cells)}
    width = len(cells[0])
    sizes = [max(c[i] for c in cells) + 1 for i in range(width)]
    # tracks have 3 or 5 cell codes; a missing top code is harmless
    alive = bytearray(b"\x01") * len(cells)
    count = [len(cofaces(c, index, sizes)) for c in cells]
    queue = [k for k in range(len(cells)) if count[k] == 1]
    while queue:
        s = queue.pop()
        if not alive[s] or count[s] != 1:
            continue
        t = next(x for x in cofaces(cells[s], index, sizes) if alive[x])
        alive[s] = alive[t] = 0
        for fc in faces(cells[t]) + faces(cells[s]):
            x = index[fc]
            if alive[x]:
                count[x] -= 1
                if count[x] == 1:
                    queue.append(x)
    return [cells[k] for k in range(len(cells)) if alive[k]]


def graph_components(vertices, edges):
    parent = {v: v for v in vertices}

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for u, v in edges:
        parent[find(u)] = find(v)
    comp = {}
    for v in vertices:
        comp.setdefault(find(v), [v, 0])
    nv = {}
    ne = {}
    for v in vertices:
        r = find(v)
        nv[r] = nv.get(r, 0) + 1
    for u, v in edges:
        r = find(u)
        ne[r] = ne.get(r, 0) + 1
    return find, {r: ne.get(r, 0) - nv[r] + 1 for r in nv}


def euler(cells):
    return sum((-1) ** dim(c) for c in cells)


FULL_BETTI_LIMIT = 20000


def check_homotopy(cells, n, target_vertices, target_edges, to_target):
    """Compare X with a target graph through the map that sends a resting
    cell to to_target(label(cell)). Returns a dict of results.
    Steps: Euler characteristic of X; Betti numbers mod 2 of X when X is
    small; elementary collapses of X down to a graph K; then, on K, the map
    on components and the chain map on first homology mod 2."""
    res = {"cells": len(cells), "dim": max(dim(c) for c in cells)}
    tfind, tb1 = graph_components(target_vertices, target_edges)
    res["betti_G"] = [len(tb1), sum(tb1.values())]
    while len(res["betti_G"]) > 1 and res["betti_G"][-1] == 0:
        res["betti_G"].pop()
    res["euler_X"] = euler(cells)
    res["euler_G"] = len(target_vertices) - len(target_edges)
    ok = res["euler_X"] == res["euler_G"]
    if len(cells) <= FULL_BETTI_LIMIT:
        res["betti_X"] = betti_mod2(cells)
        ok = ok and res["betti_X"] == res["betti_G"]
    else:
        res["betti_X"] = "skipped"
    left = collapse(cells)
    res["left_cells"] = len(left)
    res["left_dim"] = max(dim(c) for c in left)
    res["h1_iso"] = False
    if res["left_dim"] <= 1:
        lv = [c for c in left if dim(c) == 0]
        le = [tuple(faces(c)) for c in left if dim(c) == 1]
        xfind, xb1 = graph_components(lv, le)
        image = {}
        for v in lv:
            image.setdefault(xfind(v), set()).add(tfind(to_target(label(v, n))))
        single = all(len(s) == 1 for s in image.values())
        imgs = [next(iter(s)) for s in image.values()]
        bij = single and len(set(imgs)) == len(imgs) == len(tb1)
        same_b1 = bij and all(xb1[r] == tb1[next(iter(image[r]))] for r in image)
        res["components_match"] = bij
        res["b1_per_component_match"] = same_b1
        res["h1_iso"] = h1_map_iso(lv, le, n, target_vertices, target_edges, to_target)
        ok = ok and bij and same_b1 and res["h1_iso"]
    else:
        ok = False
    res["ok"] = ok
    return res


def h1_map_iso(lv, le, n, tv, te, to_target):
    """K is the graph left after the collapses (vertices lv, edges le given by
    their two ends). The inclusion of K in X is a homotopy equivalence. The
    chain map mod 2 sends a vertex to its target point, an edge whose ends
    have different targets to the target edge between them, and every other
    edge to 0. Checks that it is an isomorphism from H_1(K) to H_1(G)."""
    index0 = {v: k for k, v in enumerate(lv)}
    eidx = {frozenset(e): k for k, e in enumerate(te)}
    shift = len(index0)
    B1 = Basis()
    B1pi = Basis()
    for x, y in le:
        v = (1 << index0[x]) ^ (1 << index0[y])
        B1.add(v)
        tx, ty = to_target(label(x, n)), to_target(label(y, n))
        if tx != ty:
            key = frozenset((tx, ty))
            if key not in eidx:
                return False
            v ^= 1 << (shift + eidx[key])
        B1pi.add(v)
    rank_on_cycles = B1pi.rank() - B1.rank()
    kernel_on_cycles = len(le) - B1pi.rank()
    _, tb1 = graph_components(tv, te)
    return rank_on_cycles == sum(tb1.values()) and kernel_on_cycles == 0


# ----------------------------------------------------------------------------
# The general lemma: X(C) against Gamma_C.

def gamma(circ):
    n = circ.n
    V = [("0", p) for p in codes(n)] + [("1", q) for q in codes(n)]
    Ed = [(("0", p), ("1", q)) for p in codes(n) for q in codes(n) if circ.out(p, q)]
    return V, Ed


def check_lemma(circ, variant="lag"):
    circ = circ.prune()
    cells = build_cells(circ, variant)
    V, Ed = gamma(circ)
    return check_homotopy(cells, circ.n, V, Ed, lambda lab: lab)


# ----------------------------------------------------------------------------
# The puzzle theorem: C = [A = B] or [A < B and E(A,B)].

def order_circuit(n, e_build):
    """Build C = [A = B] or [A < B and E(A,B)] as one circuit.
    The gates x_i = a_i xor b_i come first. e_build(gates, xs) appends the
    gates of E, which may read the x_i, and returns the index of the E gate.
    The order: A < B when B has a 1 at the lowest bit where A and B differ.
    It is a strict total order on codes, which is all the proof uses."""
    gates = []
    xs = []
    for i in range(n):
        gates.append(("XOR", ("a", i), ("b", i)))
        xs.append(len(gates) - 1)
    e = e_build(gates, xs)
    # phi_{n-1} = b_{n-1} and not a_{n-1};
    # phi_i = (b_i and not a_i) or (phi_{i+1} and not x_i)
    gates.append(("ANDN", ("b", n - 1), ("a", n - 1)))
    phi = len(gates) - 1
    for i in range(n - 2, -1, -1):
        gates.append(("ANDN", ("b", i), ("a", i)))
        t1 = len(gates) - 1
        gates.append(("ANDN", ("g", phi), ("g", xs[i])))
        t2 = len(gates) - 1
        gates.append(("OR", ("g", t1), ("g", t2)))
        phi = len(gates) - 1
    acc = xs[0]
    for i in range(1, n):
        gates.append(("OR", ("g", acc), ("g", xs[i])))
        acc = len(gates) - 1
    gates.append(("AND", ("g", phi), ("g", e)))
    gates.append(("NOT", ("g", acc), ("g", acc)))
    gates.append(("OR", ("g", len(gates) - 1), ("g", len(gates) - 2)))
    return Circuit(n, gates)


def less(p, q):
    """The order: at the lowest differing bit, q has a 1."""
    for i in range(len(p)):
        if p[i] != q[i]:
            return q[i] == 1
    return False


def check_puzzle(n, e_build, variant="lag", order=True, copy=True):
    """e_build as in order_circuit. order=False uses C = [A=B] or E (a negative
    control: each move gets two edges). copy=False uses C = [A<B] and E (a
    negative control: the two copies of a position are not joined)."""
    circ = order_circuit(n, e_build)
    gates = circ.gates
    # positions in the gate list: ..., t = phi and E, neq = not acc, C = neq or t
    t, neq = len(gates) - 3, len(gates) - 2
    e_index = gates[t][2][1]
    E = lambda p, q: circ.evaluate(p, q)[e_index]
    V = codes(n)
    for p in V:
        for q in V:
            assert E(p, q) == E(q, p), "E must be symmetric"
            want = (p == q) or (less(p, q) and E(p, q) == 1)
            assert circ.out(p, q) == int(want), (p, q)
    if not order:
        gates = gates + [("OR", ("g", neq), ("g", e_index))]
    if not copy:
        gates = gates + [("ID", ("g", t), ("g", t))]
    circ = Circuit(n, gates).prune()
    cells = build_cells(circ, variant)
    Ed = [(p, q) for p in V for q in V if less(p, q) and E(p, q)]
    res = check_homotopy(cells, n, V, Ed, lambda lab: lab[1])
    res["gates"] = len(circ.gates)
    res["edges_G"] = len(Ed)
    return res


# Symmetric step relations, as builders of E gates.

def e_one_bit(gates, xs):
    """E: the codes differ in exactly one bit (the n-cube graph)."""
    par = xs[0]
    two = None
    for x in xs[1:]:
        gates.append(("AND", ("g", par), ("g", x)))
        both = len(gates) - 1
        if two is None:
            two = both
        else:
            gates.append(("OR", ("g", two), ("g", both)))
            two = len(gates) - 1
        gates.append(("XOR", ("g", par), ("g", x)))
        par = len(gates) - 1
    # "exactly one" = odd parity and no second set bit met along the chain:
    # at the second set bit the parity of the earlier bits is 1, so "two" fires.
    if two is None:
        return par
    gates.append(("ANDN", ("g", par), ("g", two)))
    return len(gates) - 1


def e_differ(gates, xs):
    """E: any two different codes (the complete graph)."""
    acc = xs[0]
    for x in xs[1:]:
        gates.append(("OR", ("g", acc), ("g", x)))
        acc = len(gates) - 1
    return acc


def e_bit0(gates, xs):
    """E: the codes differ in bit 0 (whatever the other bits do): the gate x_0."""
    return xs[0]


def e_triangle(gates, xs):
    """n = 2. E: the codes differ and neither is 3 (a triangle on 0, 1, 2
    and the lone code 3)."""
    gates.append(("OR", ("g", xs[0]), ("g", xs[1])))
    d = len(gates) - 1
    gates.append(("NAND", ("a", 0), ("a", 1)))
    gates.append(("NAND", ("b", 0), ("b", 1)))
    gates.append(("AND", ("g", len(gates) - 2), ("g", len(gates) - 1)))
    gates.append(("AND", ("g", d), ("g", len(gates) - 1)))
    return len(gates) - 1


# ----------------------------------------------------------------------------
# Instances.

def random_circuit(n, g, rng, ops=("AND", "OR", "XOR", "NAND", "NOR", "XNOR", "ANDN")):
    gates = []
    for j in range(g):
        srcs = [("a", i) for i in range(n)] + [("b", i) for i in range(n)] + [("g", k) for k in range(j)]
        x, y = rng.sample(srcs, 2)
        if j > 0 and rng.random() < 0.6:
            x = ("g", j - 1)
        gates.append((rng.choice(ops), x, y))
    return Circuit(n, gates)


def show(name, r):
    extra = f" gates={r['gates']} |E(G)|={r['edges_G']}" if "gates" in r else ""
    print(f"  {name}:{extra} cells={r['cells']} dim={r['dim']} betti X={r['betti_X']} "
          f"graph={r['betti_G']} euler {r['euler_X']}/{r['euler_G']} collapse->{r['left_dim']}-dim h1 iso={r['h1_iso']} ok={r['ok']}")


def main(quick=False):
    rng = random.Random(7)
    fails = 0
    print("General lemma: X(C) against Gamma_C, random circuits")
    runs = [(1, g) for g in (1, 2, 3, 4)] + [(2, g) for g in (2, 3, 4, 5)]
    if not quick:
        runs += [(2, 6), (2, 7), (2, 8), (3, 3), (3, 4), (3, 5)]
    for n, g in runs:
        for _ in range(1 if quick else 3):
            c = random_circuit(n, g, rng)
            r = check_lemma(c)
            fails += not r["ok"]
            show(f"n={n} gates={len(c.prune().gates)}", r)
    print("Puzzle theorem: X against G, with C = [A=B] or [A<B and E]")
    puzzles = [
        ("n=1 one move", 1, e_differ),
        ("n=2 square (2-cube graph)", 2, e_one_bit),
        ("n=2 complete graph K4", 2, e_differ),
        ("n=2 codes differing in bit 0", 2, e_bit0),
        ("n=2 triangle and a lone code", 2, e_triangle),
    ]
    if not quick:
        puzzles.append(("n=3 codes differing in bit 0", 3, e_bit0))
    for name, n, eb in puzzles:
        r = check_puzzle(n, eb)
        fails += not r["ok"]
        show(name, r)
    print("Negative controls (each should FAIL the comparison with G)")
    controls = [
        ("no order rule: each move counted twice", dict(order=False)),
        ("no copy edge: positions doubled", dict(copy=False)),
        ("b_i free while f rests at 1", dict(variant="b_always")),
    ]
    for name, kw in controls:
        r = check_puzzle(2, e_one_bit, **kw)
        fails += r["ok"]
        show(name, r)
    print("fails:", fails)
    return fails


if __name__ == "__main__":
    sys.exit(1 if main(quick="--quick" in sys.argv) else 0)

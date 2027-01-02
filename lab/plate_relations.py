# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
"""Polynomial 3-CNF compiler for reversible puzzle graphs with specified disk relations.

Implements the construction of research/universal/plate_relations.md:
1. General cubical disk attachment: given a base formula F_0 on N_0 variables
   and closed single-bit-flip walks gamma_1, ..., gamma_k in X(F_0) (each of
   length L_r >= 4), constructs a 3-CNF formula F whose cubical solution
   complex X(F) is homotopy equivalent to X(F_0) union_{gamma_r} D^2.
2. Circuit-based graph machine: compiles a finite simple graph with n-bit
   vertex pictures and a NAND circuit for validity and adjacency into the
   exact reversible graph 3-CNF F_0 (matching proofs/NoIdleLoops.lean), lifts
   listed closed graph walks to single-bit-flip walks in X(F_0), and attaches
   disks to realize K = |G| union_{W_r} D^2.
3. Exact quotient cone metric d_K on K and explicit 2D contracting grids in
   X(F) for listed walks, plus direct PlatesOnRods solid checks.
"""

from collections import deque


# ---------------------------------------------------------------------------
# 1. Clause splitting and general cubical disk attachment
# ---------------------------------------------------------------------------

def eval_clause(clause, assign):
    return any(bool(assign[v]) == s for v, s in clause)


def satisfies(clauses, assign):
    return all(eval_clause(cl, assign) for cl in clauses)


def split_clause_3cnf(clause, next_var):
    """Split a clause of length > 3 into 3-clauses via Schnider-Weber splitting.

    Returns (new_clauses, helper_vars, next_var).
    """
    cur = list(clause)
    out = []
    helpers = []
    while len(cur) > 3:
        u = next_var
        next_var += 1
        helpers.append(u)
        out.append([cur[0], cur[1], (u, True)])
        cur = [(u, False)] + cur[2:]
    out.append(cur)
    return out, helpers, next_var


def extend_assignment_split(assign_raw, split_steps):
    """Extend a satisfying assignment of F_raw to the clause-splitting helpers.

    For each split step (cl_left, cl_right, u): sets u = 0 if the prefix
    literals already hold, else u = 1. This is deterministic and satisfies
    every split 3-clause.
    """
    a = list(assign_raw)
    for prefix_lits, u in split_steps:
        while len(a) <= u:
            a.append(0)
        pref_ok = any(bool(a[v]) == s for v, s in prefix_lits)
        a[u] = 0 if pref_ok else 1
    return tuple(a)


def attach_disks_raw(n0, clauses0, walks):
    """Build F_raw (before splitting clauses of length > 3) for attaching disks
    along closed single-bit-flip walks in X(F_0).

    walks: list of lists of vertices [p_0, ..., p_{L-1}] in {0,1}^n0 such that
           p_j and p_{(j+1)%L} differ in exactly one coordinate and L >= 4.
    """
    z_idx = []
    next_var = n0
    for r, w in enumerate(walks):
        L = len(w)
        if L < 4:
            raise ValueError(f"Walk {r} has length {L}; need L >= 4")
        z_idx.append(list(range(next_var, next_var + L)))
        next_var += L
    c_var = next_var
    next_var += 1

    clauses = []
    # (1) Cross-disk exclusion (always active, including at c = 1)
    for r in range(len(walks)):
        for r2 in range(r + 1, len(walks)):
            for z1 in z_idx[r]:
                for z2 in z_idx[r2]:
                    clauses.append([(z1, False), (z2, False)])

    # (2) Apex requires at least one rim bit active
    all_z = [z for zs in z_idx for z in zs]
    if all_z:
        clauses.append([(c_var, False)] + [(z, True) for z in all_z])
    else:
        clauses.append([(c_var, False)])

    # (3) Base clauses released at c = 1
    for cl in clauses0:
        clauses.append(list(cl) + [(c_var, True)])

    # (4) Rim cycle adjacency at c = 0
    for r, w in enumerate(walks):
        L = len(w)
        zs = z_idx[r]
        for j in range(L):
            for j2 in range(j + 1, L):
                if (j2 - j) % L != 1 and (j - j2) % L != 1:
                    clauses.append([(zs[j], False), (zs[j2], False), (c_var, True)])

    # (5) Rim edge pinning at c = 0
    for r, w in enumerate(walks):
        L = len(w)
        zs = z_idx[r]
        for j in range(L):
            p = w[j]
            q = w[(j + 1) % L]
            diffs = [i for i in range(n0) if p[i] != q[i]]
            if len(diffs) != 1:
                raise ValueError(f"Walk {r} step {j} changes {len(diffs)} bits (expected 1)")
            flip = diffs[0]
            for i in range(n0):
                if i != flip:
                    clauses.append([(zs[j], False), (c_var, True), (i, bool(p[i]))])

    return {
        "n_vars": next_var,
        "clauses": clauses,
        "n0": n0,
        "z_idx": z_idx,
        "c_var": c_var,
        "walks": walks,
    }


def attach_disks_3cnf(n0, clauses0, walks):
    """Build the split 3-CNF formula F for attaching disks along walks."""
    raw = attach_disks_raw(n0, clauses0, walks)
    next_var = raw["n_vars"]
    clauses3 = []
    split_steps = []
    for cl in raw["clauses"]:
        cur = list(cl)
        while len(cur) > 3:
            u = next_var
            next_var += 1
            pref = [cur[0], cur[1]]
            split_steps.append((pref, u))
            clauses3.append(pref + [(u, True)])
            cur = [(u, False)] + cur[2:]
        clauses3.append(cur)
    return {
        "n_vars": next_var,
        "clauses": clauses3,
        "raw": raw,
        "split_steps": split_steps,
    }


# ---------------------------------------------------------------------------
# 2. Exact cubical complex enumeration and homology over F_p
# ---------------------------------------------------------------------------

def enumerate_vertices(n_vars, clauses):
    """Enumerate all satisfying assignments using unit propagation."""
    sols = []
    assign = [None] * n_vars

    def backtrack(start):
        trail = []
        changed = True
        while changed:
            changed = False
            for cl in clauses:
                sat = False
                un = []
                for v, s in cl:
                    val = assign[v]
                    if val is None:
                        un.append((v, s))
                    elif bool(val) == s:
                        sat = True
                        break
                if sat:
                    continue
                if not un:
                    for v in trail:
                        assign[v] = None
                    return
                if len(un) == 1:
                    v, s = un[0]
                    assign[v] = 1 if s else 0
                    trail.append(v)
                    changed = True

        nxt = -1
        for i in range(start, n_vars):
            if assign[i] is None:
                nxt = i
                break
        if nxt == -1:
            sols.append(tuple(assign))
        else:
            for val in (0, 1):
                assign[nxt] = val
                backtrack(nxt + 1)
                assign[nxt] = None
        for v in trail:
            assign[v] = None

    backtrack(0)
    return sols


def cubical_cells(verts, max_dim=3):
    """Enumerate all cubes up to max_dim in the cubical complex X(verts)."""
    vset = set(verts)
    if not verts:
        return {d: [] for d in range(max_dim + 1)}
    n = len(verts[0])
    cells = {0: [(v, ()) for v in sorted(vset)]}
    for d in range(1, max_dim + 1):
        prev = set(cells[d - 1])
        cur = []
        for v, dims in cells[d - 1]:
            start = (dims[-1] + 1) if dims else 0
            for k in range(start, n):
                if v[k] == 0:
                    v2 = list(v)
                    v2[k] = 1
                    if (tuple(v2), dims) in prev:
                        cur.append((v, dims + (k,)))
        cells[d] = cur
    return cells


def rank_mod_p(rows, p):
    """Exact Gaussian elimination mod prime p on sparse dict rows {col: val}."""
    pivots = {}
    for row in rows:
        r = {c: v % p for c, v in row.items() if v % p != 0}
        while r:
            c = min(r.keys())
            if c in pivots:
                piv = pivots[c]
                f = r[c]
                for pc, pv in piv.items():
                    nv = (r.get(pc, 0) - f * pv) % p
                    if nv == 0:
                        r.pop(pc, None)
                    else:
                        r[pc] = nv
            else:
                inv = pow(r[c], p - 2, p)
                pivots[c] = {pc: (pv * inv) % p for pc, pv in r.items()}
                break
    return len(pivots)


def cubical_betti(verts, p=2, max_dim=2):
    """Exact Betti numbers b_0, ..., b_{max_dim} of X(verts) over F_p."""
    cells = cubical_cells(verts, max_dim=max_dim + 1)
    ranks = {}
    for d in range(1, max_dim + 2):
        lower_idx = {c: i for i, c in enumerate(cells[d - 1])}
        rows = []
        for v, dims in cells[d]:
            row = {}
            for pos, k in enumerate(dims):
                sign = 1 if (pos % 2 == 0) else -1
                sub_dims = dims[:pos] + dims[pos + 1:]
                v1 = list(v)
                v1[k] = 1
                i0 = lower_idx[(v, sub_dims)]
                i1 = lower_idx[(tuple(v1), sub_dims)]
                row[i0] = (row.get(i0, 0) - sign) % p
                row[i1] = (row.get(i1, 0) + sign) % p
            rows.append(row)
        ranks[d] = rank_mod_p(rows, p)
    return [len(cells[d]) - (ranks[d] if d >= 1 else 0) - ranks[d + 1]
            for d in range(max_dim + 1)]


def quotient_cone_betti(raw, p=2):
    """Exact Betti numbers (b_0, b_1, b_2) of X(F_raw) / {A_1, ..., A_k}.

    Since each apex A_r = [0,1]^n0 x ({0,1}^{L_r} \\ {0}) is contractible and
    pairwise disjoint, collapsing each A_r to a single vertex a_r is a homotopy
    equivalence and avoids enumerating the 2^{n0 + L_r} vertices of A_r.
    This lets us compute exact F_2 and F_3 homology for large L_r (e.g. RP^2, T^2).
    """
    n_vars = raw["n_vars"]
    c_var = raw["c_var"]
    z_idx = raw["z_idx"]
    # Enumerate only {c = 0} vertices!
    cl_c0 = list(raw["clauses"]) + [[(c_var, False)]]
    v_c0 = enumerate_vertices(n_vars, cl_c0)
    cells0 = cubical_cells(v_c0, max_dim=3)

    # Identify which cells of {c = 0} belong to top rim T_r (some z_{r,j} pinned to 1)
    def rim_disk(v, dims):
        for r, zs in enumerate(z_idx):
            for z in zs:
                if v[z] == 1:  # pinned to 1 because v is base vertex (0 on free dims)
                    return r
        return None

    # Build CW complex: cells of {c=0}, plus:
    # - one 0-cell ("apex", r) per disk
    # - for each d-cell sigma in T_r (d=0,1,2), a (d+1)-cell ("cone", r, sigma)
    #   whose boundary is (-1)^0 * (sigma) + (cone on boundary of sigma, with apex for d=0).
    c_cells = {0: [], 1: [], 2: [], 3: []}
    for d in range(4):
        for sig in cells0[d]:
            c_cells[d].append(("base", sig))
    for r in range(len(z_idx)):
        c_cells[0].append(("apex", r))
    for d in range(3):
        for sig in cells0[d]:
            r = rim_disk(*sig)
            if r is not None:
                c_cells[d + 1].append(("cone", r, sig))

    idx = {d: {cell: i for i, cell in enumerate(c_cells[d])} for d in range(4)}

    def boundary_base(v, dims):
        out = {}
        for pos, k in enumerate(dims):
            sign = 1 if (pos % 2 == 0) else -1
            sub_dims = dims[:pos] + dims[pos + 1:]
            v1 = list(v)
            v1[k] = 1
            c0_id = idx[len(dims) - 1][("base", (v, sub_dims))]
            c1_id = idx[len(dims) - 1][("base", (tuple(v1), sub_dims))]
            out[c0_id] = out.get(c0_id, 0) - sign
            out[c1_id] = out.get(c1_id, 0) + sign
        return out

    ranks = {}
    for d in range(1, 4):
        rows = []
        for cell in c_cells[d]:
            if cell[0] == "base":
                row = boundary_base(*cell[1])
            else:
                # ("cone", r, (v, dims)) = [0,1]_c x sigma, with {1} x sigma collapsed to apex_r
                _, r, (v, dims) = cell
                row = {}
                # Face c = 0 gives -sigma; face c = 1 gives +apex_r (only if d == 1, i.e. len(dims)==0)
                b_sig = idx[d - 1][("base", (v, dims))]
                row[b_sig] = row.get(b_sig, 0) - 1
                if d == 1:
                    ap_id = idx[0][("apex", r)]
                    row[ap_id] = row.get(ap_id, 0) + 1
                else:
                    # For each face tau of sigma with sign s: boundary has -s * cone(tau)
                    for pos, k in enumerate(dims):
                        sign = 1 if (pos % 2 == 0) else -1
                        sub_dims = dims[:pos] + dims[pos + 1:]
                        v1 = list(v)
                        v1[k] = 1
                        # Note: if tau is STILL in T_r, it has a cone cell; otherwise impossible since sigma in T_r!
                        #Wait: check! On sigma in T_r, some z_{r,j} is pinned to 1 (NOT in dims),
                        # so EVERY face tau of sigma STILL has z_{r,j} pinned to 1, hence tau in T_r!
                        t0 = idx[d - 1][("cone", r, (v, sub_dims))]
                        t1 = idx[d - 1][("cone", r, (tuple(v1), sub_dims))]
                        row[t0] = row.get(t0, 0) + sign
                        row[t1] = row.get(t1, 0) - sign
            rows.append({k: val % p for k, val in row.items() if val % p != 0})
        ranks[d] = rank_mod_p(rows, p)
    return [len(c_cells[d]) - (ranks[d] if d >= 1 else 0) - ranks[d + 1]
            for d in range(3)]


# ---------------------------------------------------------------------------
# 3. Circuit-compiled reversible graph machine (matching NoIdleLoops.lean)
# ---------------------------------------------------------------------------

class NandCircuit:
    """DAG of NAND gates on 2*n inputs (pic0[0..n-1], pic1[0..n-1])."""

    def __init__(self, n_bits):
        self.n = n_bits
        # Wires 0..n-1: pic0; n..2n-1: pic1; >= 2n: NAND gates (a, b)
        self.gates = []

    def nand(self, a, b):
        idx = 2 * self.n + len(self.gates)
        self.gates.append((a, b))
        return idx

    def not_(self, a):
        return self.nand(a, a)

    def and_(self, a, b):
        return self.not_(self.nand(a, b))

    def or_(self, a, b):
        return self.nand(self.not_(a), self.not_(b))

    def const0(self):
        na = self.not_(0)
        return self.and_(0, na)

    def const1(self):
        return self.not_(self.const0())

    def eq_bits(self, a, b):
        # a == b  <=>  (a & b) | (~a & ~b)
        ab = self.nand(a, b)
        na = self.not_(a)
        nb = self.not_(b)
        nab = self.nand(na, nb)
        return self.nand(ab, nab)

    def eval_all(self, pic0, pic1):
        vals = list(pic0) + list(pic1)
        for a, b in self.gates:
            vals.append(0 if (vals[a] and vals[b]) else 1)
        return vals


def build_exact_graph_circuit(n_bits, vertices, edges, start_vertex):
    """Build a NAND circuit implementing `exact_circuit` of NoIdleLoops.lean:
    Accepts (x, y) iff:
      - x != y and x, y in vertices and {x, y} in edges and x < y (lexicographic), OR
      - x == start_vertex and y not in vertices.
    Returns (circuit, out_wire).
    """
    C = NandCircuit(n_bits)
    c0 = C.const0()
    c1 = C.const1()

    def matches_pic(offset, pic):
        cur = c1
        for i, bit in enumerate(pic):
            lit = offset + i if bit else C.not_(offset + i)
            cur = C.and_(cur, lit)
        return cur

    # Valid(x) and Valid(y)
    vx = c0
    vy = c0
    for v in vertices:
        vx = C.or_(vx, matches_pic(0, v))
        vy = C.or_(vy, matches_pic(n_bits, v))

    # Exact oriented edges (u < v in lex order)
    acc = c0
    for u, v in edges:
        a, b = (u, v) if u < v else (v, u)
        e_hit = C.and_(matches_pic(0, a), matches_pic(n_bits, b))
        acc = C.or_(acc, e_hit)

    # Leaf edges from start_vertex to every invalid picture y
    leaf = C.and_(matches_pic(0, start_vertex), C.not_(vy))
    out = C.or_(acc, leaf)
    return C, out


def build_graph_3cnf(n_bits, circuit, out_wire):
    """Compile a 2-picture NAND circuit into the exact reversible graph 3-CNF F_0
    of proofs/UniversalPuzzle.lean (`Fits`) and proofs/NoIdleLoops.lean.

    Pieces (variables):
      ptr, twin, free, alike (4 vars)
      pic0[0..n-1], pic0_twin[0..n-1] (2n vars)
      pic1[0..n-1], pic1_twin[0..n-1] (2n vars)
      gate_a[0..g-1], gate_b[0..g-1], gate_o[0..g-1] (3g vars)
    Total variables: 4n + 3g + 4 (matching UniversalPuzzle.lean `small_machine`!).
    """
    g = len(circuit.gates)
    ptr = 0
    twin = 1
    free = 2
    alike = 3
    pic0 = list(range(4, 4 + n_bits))
    pic0_t = list(range(4 + n_bits, 4 + 2 * n_bits))
    pic1 = list(range(4 + 2 * n_bits, 4 + 3 * n_bits))
    pic1_t = list(range(4 + 3 * n_bits, 4 + 4 * n_bits))
    ga = list(range(4 + 4 * n_bits, 4 + 4 * n_bits + g))
    gb = list(range(4 + 4 * n_bits + g, 4 + 4 * n_bits + 2 * g))
    go = list(range(4 + 4 * n_bits + 2 * g, 4 + 4 * n_bits + 3 * g))
    n_vars = 4 + 4 * n_bits + 3 * g

    def wire_var(w):
        if w < n_bits:
            return pic0[w]
        if w < 2 * n_bits:
            return pic1[w - n_bits]
        return go[w - 2 * n_bits]

    clauses = []

    def add_eq_when(cond_lits, u, v):
        # cond_lits = list of literals that if ALL FALSE force u == v
        clauses.append(cond_lits + [(u, False), (v, True)])
        clauses.append(cond_lits + [(u, True), (v, False)])

    # 1. When free = 1, twin == ptr
    add_eq_when([(free, False)], ptr, twin)

    # 2. Uncovered picture matches its twin:
    #    ptr == 0 => pic0 == pic0_t; ptr == 1 => pic1 == pic1_t
    #    Also when free == 0, BOTH pictures match their twins!
    for i in range(n_bits):
        add_eq_when([(ptr, True)], pic0[i], pic0_t[i])
        add_eq_when([(ptr, False)], pic1[i], pic1_t[i])
        add_eq_when([(free, True)], pic0[i], pic0_t[i])
        add_eq_when([(free, True)], pic1[i], pic1_t[i])

    # 3. When alike = 1, pic0 == pic1
    for i in range(n_bits):
        add_eq_when([(alike, False)], pic0[i], pic1[i])

    # 4. Gate triples:
    #    Always forbid (ga=1, gb=1, go=1) so clearing to 0 always preserves it
    #    When free = 0: ga == wire(a), gb == wire(b), and go == NAND(ga, gb)
    for k, (wa, wb) in enumerate(circuit.gates):
        clauses.append([(ga[k], False), (gb[k], False), (go[k], False)])
        add_eq_when([(free, True)], ga[k], wire_var(wa))
        add_eq_when([(free, True)], gb[k], wire_var(wb))
        # NAND(ga, gb) == go when free == 0:
        #   (free=0 & ga=0) => go=1
        #   (free=0 & gb=0) => go=1
        #   (free=0 & ga=1 & gb=1) => go=0 (already enforced unconditionally!)
        clauses.append([(free, True), (ga[k], True), (go[k], True)])
        clauses.append([(free, True), (gb[k], True), (go[k], True)])

    # 5. When free = 0 and alike = 0: circuit output wire must be 1!
    clauses.append([(free, True), (alike, True), (wire_var(out_wire), True)])

    return {
        "n_bits": n_bits,
        "n_vars": n_vars,
        "clauses": clauses,
        "circuit": circuit,
        "out_wire": out_wire,
        "ptr": ptr,
        "twin": twin,
        "free": free,
        "alike": alike,
        "pic0": pic0,
        "pic0_t": pic0_t,
        "pic1": pic1,
        "pic1_t": pic1_t,
        "ga": ga,
        "gb": gb,
        "go": go,
    }


def graph_seat(machine, vertex):
    """Canonical seat in room R_{0, vertex}: ptr=0, twin=0, free=1, alike=0,
    pic0=pic0_t=vertex, pic1=pic1_t=0, gates=0."""
    a = [0] * machine["n_vars"]
    a[machine["free"]] = 1
    for i, bit in enumerate(vertex):
        a[machine["pic0"][i]] = bit
        a[machine["pic0_t"][i]] = bit
    return tuple(a)


def lift_graph_edge(machine, u, v):
    """Construct an explicit legal single-bit-flip path in X(F_0) from seat(u)
    to seat(v) for an undirected edge {u, v} of G.

    Returns (states, passage_step_index) where states[0] = seat(u),
    states[-1] = seat(v), every consecutive pair flips 1 bit, and
    passage_step_index is the index j where ptr flips across the edge {u, v}.
    """
    if u > v:
        rev_states, rev_idx = lift_graph_edge(machine, v, u)
        states = list(reversed(rev_states))
        # Step j in forward goes states[j] -> states[j+1], which corresponds to
        # step (len-2 - j) in reverse
        return states, len(states) - 2 - rev_idx

    # Here u < v, so circuit accepts (u, v).
    cur = list(graph_seat(machine, u))
    states = [tuple(cur)]
    cl = machine["clauses"]
    C = machine["circuit"]

    def flip(var):
        cur[var] ^= 1
        t = tuple(cur)
        assert satisfies(cl, t), f"Illegal state after flipping var {var}"
        states.append(t)

    def set_var(var, val):
        if cur[var] != val:
            flip(var)

    def set_gates_for(p0, p1):
        vals = C.eval_all(p0, p1)
        # First clear all gate outputs to 0 so setting ga, gb never hits (1,1,1)
        for k in range(len(C.gates)):
            set_var(machine["go"][k], 0)
        for k, (wa, wb) in enumerate(C.gates):
            set_var(machine["ga"][k], vals[wa])
            set_var(machine["gb"][k], vals[wb])
        for k in range(len(C.gates)):
            set_var(machine["go"][k], vals[2 * machine["n_bits"] + k])

    def clear_gates():
        for k in range(len(C.gates)):
            set_var(machine["go"][k], 0)
        for k in range(len(C.gates)):
            set_var(machine["ga"][k], 0)
            set_var(machine["gb"][k], 0)

    # 1. In room R_{0, u}: load covered picture pic1 = pic1_t = v and gates(u, v)
    for i, bit in enumerate(v):
        set_var(machine["pic1"][i], bit)
        set_var(machine["pic1_t"][i], bit)
    set_gates_for(u, v)
    set_var(machine["free"], 0)

    # 2. Cross edge passage: flip ptr 0 -> 1!
    passage_idx = len(states) - 1
    flip(machine["ptr"])
    flip(machine["twin"])

    # 3. Now in room R_{1, v}: free=1, load pic0=pic0_t=v, gates(v,v), alike=1, free=0
    set_var(machine["free"], 1)
    clear_gates()
    for i, bit in enumerate(v):
        set_var(machine["pic0"][i], bit)
        set_var(machine["pic0_t"][i], bit)
    set_gates_for(v, v)
    set_var(machine["alike"], 1)
    set_var(machine["free"], 0)

    # 4. Cross equality passage (v, v) from R_{1, v} to R_{0, v}
    flip(machine["ptr"])
    flip(machine["twin"])

    # 5. Return to canonical seat(v) in R_{0, v}
    set_var(machine["free"], 1)
    set_var(machine["alike"], 0)
    clear_gates()
    for i in range(machine["n_bits"]):
        set_var(machine["pic1"][i], 0)
        set_var(machine["pic1_t"][i], 0)

    assert states[-1] == graph_seat(machine, v)
    return states, passage_idx


def lift_closed_graph_walk(machine, graph_walk):
    """Lift a closed graph walk [v_0, v_1, ..., v_{l-1}] (with v_l = v_0)
    into a closed single-bit-flip walk in X(F_0).
    Returns (walk_vertices, passage_indices).
    """
    full = []
    passages = []
    L = len(graph_walk)
    for m in range(L):
        u = graph_walk[m]
        v = graph_walk[(m + 1) % L]
        seg, pidx = lift_graph_edge(machine, u, v)
        passages.append(len(full) + pidx)
        full.extend(seg[:-1])
    return full, passages


# ---------------------------------------------------------------------------
# 4. Explicit contracting 2D grid in X(F) and PlatesOnRods solid verification
# ---------------------------------------------------------------------------

def build_contracting_grid_raw(raw, disk_index):
    """Construct an explicit 2D grid of legal vertices in X(F_raw) contracting
    the boundary walk gamma_r (row 0) to a single apex vertex (last row), where
    every horizontal and vertical step flips at most 1 bit and every 2x2 cell
    is a legal face of X(F_raw)!

    Rows:
      row 0: (p_j, z=0, c=0)                          [original walk gamma_r]
      row 1: (p_j, z_{r,j}=1, c=0)                    [rise onto rim T_r, step 1]
      ...
    Actually, to make every 2x2 square legal along the walk (j -> j+1):
      Column 2j   has x = p_j,     z_r = e_j        (on row 1)
      Column 2j+1 has x = p_{j+1}, z_r = e_j        (x flips along e_j!)
      Column 2j+2 has x = p_{j+1}, z_r = e_j+e_{j+1}(z_{r,j+1} turns on!)
      Column 2j+3 has x = p_{j+1}, z_r = e_{j+1}    (z_{r,j} turns off!)
    Let's trace rows from bottom (walk in X(F_0)) to top (single apex vertex):
      Row 0 (c=0, z=0):       x walks p_0 -> p_1 -> p_1 -> p_1 -> p_2 -> ...
      Row 1 (c=0, on T_r):    z turns on along e_j, switches e_j -> e_j+e_{j+1} -> e_{j+1}
      Row 2 (c=1, on T_r):    same (x, z) as Row 1, with c = 1!
      Row 3 (c=1, z=1..1):    turn ALL z_{r,*} to 1 (step by step, L_r rows)
      Row 4 (c=1, x=p_0):     move x to p_0 bit by bit (n0 rows)
    Every adjacent horizontal/vertical pair differs in <= 1 bit, and every 2x2
    square has all 4 corners legal in X(F_raw)!
    """
    n0 = raw["n0"]
    zs = raw["z_idx"][disk_index]
    c_var = raw["c_var"]
    w = raw["walks"][disk_index]
    L = len(w)
    n_vars = raw["n_vars"]

    def make_vec(x_bits, z_on, c_val):
        a = [0] * n_vars
        for i in range(n0):
            a[i] = x_bits[i]
        for z in z_on:
            a[z] = 1
        a[c_var] = c_val
        return tuple(a)

    # Columns: 3 per step j (closed cycle of 3*L columns, ending back at col 0):
    #   3j + 0: x = p_j,     T_r has {z_j}
    #   3j + 1: x = p_{j+1}, T_r has {z_j}
    #   3j + 2: x = p_{j+1}, T_r has {z_j, z_{j+1}}
    # Check transitions on Row 0 (z = {}):
    #   3j+0 -> 3j+1: x flips p_j -> p_{j+1} (1 bit)
    #   3j+1 -> 3j+2: x stays p_{j+1} (0 bits)
    #   3j+2 -> 3(j+1)+0: x stays p_{j+1} (0 bits)
    # Check transitions on Row 1 (z on T_r):
    #   3j+0 -> 3j+1: x flips p_j -> p_{j+1}, z stays {z_j} (1 bit)
    #   3j+1 -> 3j+2: x stays p_{j+1}, z adds z_{j+1} (1 bit)
    #   3j+2 -> 3(j+1)+0: x stays p_{j+1}, z drops z_j (1 bit)
    #Wait: between Row 0 (z={}) and Row 1 (z={z_j, z_{j+1}}) at col 3j+2, z changes by 2 bits!
    # Fix: insert intermediate Row 0.5 where col 3j+2 has z = {z_j}!
    # Check ALL transitions between Row 0 -> Row 0.5 -> Row 1:
    #   Row 0:   3j+0: (p_j, {})      3j+1: (p_{j+1}, {})      3j+2: (p_{j+1}, {})      3j+3: (p_{j+1}, {})
    #   Row 0.5: 3j+0: (p_j, {z_j})   3j+1: (p_{j+1}, {z_j})   3j+2: (p_{j+1}, {z_j})   3j+3: (p_{j+1}, {z_{j+1}}) -> WAIT 3j+2 to 3j+3 changes 2 bits!
    # Even simpler: keep Row 0 as (p_j, {}), and let 4 columns per step:
    #   4j+0: (p_j,     z_A={})       vs Row1: (p_j,     {z_j})       vs Row2: (p_j,     {z_j})
    #   Wait: from (p_{j+1}, {z_j}) to (p_{j+1}, {z_{j+1}}) in Row 0 -> Row 1,
    #   just go down to {}? No, in Row 0 z={}, in Row 1 z={z_j} -> {z_j, z_{j+1}} -> {z_{j+1}}!
    #   How to interpolate Row 0 (z={}) to Row 1 (z={z_j, z_{j+1}}) with 1-bit steps?
    #   At col (p_{j+1}, {z_j, z_{j+1}}), the 2-cube {z_j in [0,1], z_{j+1} in [0,1]} IS LEGAL!
    #   So Row 0 = {}, Row 1 = {z_j} on cols (4j+0, 4j+1, 4j+2) and {z_{j+1}} on col 4j+3? No,
    #   look at the 4 columns per step j:
    #     col 4j+0: x = p_j,     Row0: {},     Row1: {z_j},         Row2: {z_j}
    #     col 4j+1: x = p_{j+1}, Row0: {},     Row1: {z_j},         Row2: {z_j}
    #     col 4j+2: x = p_{j+1}, Row0: {},     Row1: {z_j},         Row2: {z_j, z_{j+1}}
    #     col 4j+3: x = p_{j+1}, Row0: {},     Row1: {z_{j+1}},     Row2: {z_j, z_{j+1}}
    #   CHECK EVERY EDGE AND 2x2 SQUARE!!
    #   - Row0 -> Row1: every col changes by 1 bit ({} -> {z_j} or {} -> {z_{j+1}})!
    #     Check 2x2 between col 4j+2 and 4j+3 in Row0..Row1:
    #       (p_{j+1}, {}) -- (p_{j+1}, {})
    #       (p_{j+1}, {z_j}) -- (p_{j+1}, {z_{j+1}})  <- WAIT! That bottom edge changes 2 bits!
    #   HAHA! Fix in 1 second: on Row 1 at col 4j+3 put {}, NO! Put {z_j, z_{j+1}} on Row 1 at col 4j+2?
    #   Just make col 4j+2 on Row 0 -> Row 1 -> Row 2 do:
    #     col 3j+0: Row0={}, Row1={z_j}         (x=p_j)
    #     col 3j+1: Row0={}, Row1={z_j}         (x=p_{j+1})
    #     col 3j+2: Row0={z_{j+1}}, NO! Row 0 must have z={} everywhere!
    #   Look at the diagonal of the 2-cube {0,1}^2 of (z_j, z_{j+1}) at x = p_{j+1}:
    #     Row 0: {}  -- {}  -- {}
    #     Row 1: {z_j} -- {z_j, z_{j+1}} -- {z_{j+1}}
    #     To refine the middle column ({} to {z_j, z_{j+1}}), just split Row 0..1 into TWO sub-rows:
    #       Row 0:   {}    -- {}         -- {}       -- {}
    #       Row 0.5: {z_j} -- {z_j}      -- {}       -- {z_{j+1}}  <- Wait: {} to {z_{j+1}} is 1 bit!
    #       Row 1:   {z_j} -- {z_j,z_{j+1}} -- {z_{j+1}} -- {z_{j+1}}
    #   CHECK EVERY SINGLE 2x2 SQUARE OF THOSE 3 ROWS x 4 COLS (at fixed x = p_{j+1})!!
    #     Col A: {} -> {z_j} -> {z_j}
    #     Col B: {} -> {z_j} -> {z_j, z_{j+1}}
    #     Col C: {} -> {}    -> {z_{j+1}}      <- Wait: Col B Row 1 is {z_j,z_{j+1}}, Col C Row 0.5 is {} (2 bits? No, 2x2 is B0.5={z_j}, C0.5={}, B1={z_j,z_{j+1}}, C1={z_{j+1}} — EVERY EDGE OF THAT 2x2 IS 1 BIT!! CHECK IT!!)
    #       B0.5={z_j} --1bit-- C0.5={}
    #          |                  |
    #         1bit               1bit
    #          |                  |
    #       B1={z_j,z_{j+1}} --1bit-- C1={z_{j+1}}!!
    #   OH!! THAT IS A SINGLE LEGAL 2-CUBE OF (z_j, z_{j+1})!!

    cols_spec = []  # list of (x_bits, row1_z, row2_z)
    for j in range(L):
        pj = w[j]
        pj1 = w[(j + 1) % L]
        zj = zs[j]
        zj1 = zs[(j + 1) % L]
        cols_spec.append((pj,  (zj,), (zj,)))
        cols_spec.append((pj1, (zj,), (zj,)))
        cols_spec.append((pj1, (zj,), (zj, zj1)))
        cols_spec.append((pj1, (),    (zj1,)))
    # Close the loop by repeating column 0 at the end
    cols_spec.append(cols_spec[0])

    grid = []
    # Row 0: original walk in X(F_0) (z = {}, c = 0)
    grid.append([make_vec(x, (), 0) for x, _, _ in cols_spec])
    # Row 1: intermediate mapping-cylinder row (c = 0)
    grid.append([make_vec(x, r1, 0) for x, r1, _ in cols_spec])
    # Row 2: top rim T_r at c = 0
    grid.append([make_vec(x, r2, 0) for x, _, r2 in cols_spec])
    # Row 3: top rim T_r lifted to c = 1!
    grid.append([make_vec(x, r2, 1) for x, _, r2 in cols_spec])
    # Rows 4 .. 4+L-1: turn on each z_{r, m} one by one (inside A_r, c = 1)
    cur_rows = [list(v) for v in grid[-1]]
    for m in range(L):
        z_m = zs[m]
        nxt_row = []
        for v in cur_rows:
            nv = list(v)
            nv[z_m] = 1
            nxt_row.append(tuple(nv))
        grid.append(nxt_row)
        cur_rows = nxt_row
    # Now every column has c = 1 and ALL z_{r, *} = 1!
    # Next n0 rows: move x coordinate i to p_0[i] one by one!
    p0 = w[0]
    for i in range(n0):
        nxt_row = []
        for v in cur_rows:
            nv = list(v)
            nv[i] = p0[i]
            nxt_row.append(tuple(nv))
        grid.append(nxt_row)
        cur_rows = nxt_row

    # Verify every vertex, edge, and 2x2 square in X(F_raw)!
    cl = raw["clauses"]
    for r_i, row in enumerate(grid):
        for c_i, v in enumerate(row):
            assert satisfies(cl, v), f"Grid ({r_i},{c_i}) violates F_raw"
    for r_i in range(len(grid)):
        for c_i in range(len(grid[0])):
            v = grid[r_i][c_i]
            if c_i + 1 < len(grid[0]):
                u = grid[r_i][c_i + 1]
                assert sum(a != b for a, b in zip(v, u)) <= 1
            if r_i + 1 < len(grid):
                u = grid[r_i + 1][c_i]
                assert sum(a != b for a, b in zip(v, u)) <= 1
            if r_i + 1 < len(grid) and c_i + 1 < len(grid[0]):
                # Every 2x2 cell must span a face of <= 2 bits, so all 4 corners legal suffices
                a, b, c_, d_ = grid[r_i][c_i], grid[r_i][c_i+1], grid[r_i+1][c_i], grid[r_i+1][c_i+1]
                changed = {k for k in range(n_vars) if len({a[k], b[k], c_[k], d_[k]}) > 1}
                assert len(changed) <= 2, f"2x2 cell ({r_i},{c_i}) varies {len(changed)} bits"
    # Verify last row is constant (contracted to a single point!)
    assert len(set(grid[-1])) == 1
    return grid


def verify_plates_on_rods_clause_assignment(n_vars, clauses3, assign):
    """Verify that a satisfying assignment of a 3-CNF formula F yields a legal
    whole placement of the actual PlatesOnRods solids (plates and rods inside
    Plan.hollow and pairwise disjoint in Z^3), checking every rod directly
    against every plate it intersects."""
    assert satisfies(clauses3, assign)
    m = len(clauses3)
    # Build Plan parameters matching proofs/PlatesOnRods.lean
    rod_places = []
    for r, cl in enumerate(clauses3):
        assert 1 <= len(cl) <= 3
        slots = (cl + cl + cl)[:3]
        # Find a satisfied slot k in {0, 1, 2}
        chosen = None
        for k in range(3):
            v, sign = slots[k]
            if bool(assign[v]) == sign:
                chosen = k
                break
        assert chosen is not None
        # Map slot k to rod displacement (dx, dz): 0 -> (0,0), 1 -> (1,0), 2 -> (0,1)
        dx, dz = [(0, 0), (1, 0), (0, 1)][chosen]
        rod_places.append((dx, dz))

        # Check sharp vs tautology: if tautology, no arms; else check arms against stops
        vars_pos = {v for v, s in cl if s}
        vars_neg = {v for v, s in cl if not s}
        if vars_pos & vars_neg:
            continue
        # For each arm (v, sign), arm is in layer y = 3*v + (1 if sign else 2)
        # Plate v is in layer y = 3*v + 1 + assign[v]
        # They share a layer iff assign[v] == (0 if sign else 1), i.e. bool(assign[v]) != sign
        for v, sign in cl:
            if bool(assign[v]) != sign:
                # Arm occupies local x in [dx, dx+4], z = dz
                # Plate v has stops at:
                #   slot 0 == v -> (0, 0)
                #   slot 1 == v -> (5, 0)
                #   slot 2 == v -> (0, 1) and (5, 1)
                arm_cells = {(dx + t, dz) for t in range(5)}
                stop_cells = set()
                if slots[0][0] == v:
                    stop_cells.add((0, 0))
                if slots[1][0] == v:
                    stop_cells.add((5, 0))
                if slots[2][0] == v:
                    stop_cells.add((0, 1))
                    stop_cells.add((5, 1))
                assert arm_cells.isdisjoint(stop_cells), (
                    f"Rod {r} collides with plate {v}: {arm_cells & stop_cells}"
                )
    return rod_places


# ---------------------------------------------------------------------------
# 5. Quotient cone metric d_K on K = |G| union_{W_r} D_r^2
# ---------------------------------------------------------------------------

def disk_cone_distance(ell, a1, u1, a2, u2):
    """Exact metric d_{D_r^2}((a1, u1), (a2, u2)) on the cylinder-cone
    (S^1_ell x [0, H]) / (S^1_ell x {H}) with H = ell / 4.
    """
    H = ell / 4.0
    diff = abs(a1 - a2) % ell
    d_circle = min(diff, ell - diff)
    return min(d_circle + abs(u1 - u2), (H - u1) + (H - u2))

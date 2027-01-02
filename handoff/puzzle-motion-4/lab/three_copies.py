"""The machine with three copies from a circuit, and its loops in a small model.

`rules(circuit)` writes the machine of research/universal/three_copies.md as a list of rules. A rule is a list
of choices (piece, place), and at least one of them has to hold. `flip` plays one legal flip from any legal
state. `count_loops` counts the independent loops of a puzzle or of a machine in which a stored face is one piece of
data. Run the file to print a machine in DIMACS form or the table of loops.
"""

import itertools
import sys


class Circuit:
    """NAND gates on n inputs. Wire i < n is an input and wire n + k is gate k."""

    def __init__(self, n, gates, out):
        self.n, self.gates, self.out = n, list(gates), out
        assert all(a < n + k and b < n + k for k, (a, b) in enumerate(self.gates))

    def values(self, x):
        v = list(x)
        for a, b in self.gates:
            v.append(not (v[a] and v[b]))
        return v

    def accepts(self, x):
        return bool(self.values(x)[self.out])


CORNERS = ("low", "p", "q", "high")


def proof_rules(circuit):
    """All rules for one written proof. Visible pieces are ("x", v)."""
    n, out = circuit.n, []
    for v in range(n):
        low, high, x = ("low", v), ("high", v), ("x", v)
        p, q = ("p", v), ("q", v)
        out += [[(low, 0), (x, 1)], [(x, 0), (high, 1)]]
        out += [[(p, 0), (q, 0), (low, 1)], [(high, 0), (p, 1), (q, 1)]]
        for s, a, b in (("p", p, q), ("q", q, p)):
            here, there = ("count", s, v, 0), ("count", s, v + 1, 0)
            out += [[(low, 0), (a, 1)], [(a, 0), (high, 1)], [(here, 0), (there, 1)]]
            out += [[(a, 0), (b, 1), (there, 1)], [(here, 0), (a, 0), (b, 1)]]
    for j in range(n + 1):
        for s in "pq":
            a, b = ("count", s, j, 0), ("count", s, j, 1)
            out += [[(a, 0), (b, 1)], [(a, 1), (b, 0)]]
    for c in CORNERS:
        wire = [(c, v) for v in range(n)] + [("gate", c, k) for k in range(len(circuit.gates))]
        out.append([(wire[circuit.out], 1)])
        for k, (a, b) in enumerate(circuit.gates):
            g = wire[n + k]
            out += [[(wire[a], 1), (g, 1)], [(wire[b], 1), (g, 1)], [(wire[a], 0), (wire[b], 0), (g, 0)]]
    return out


def long_rules(circuit):
    """The rules before cutting. A hidden piece of copy c is (c, piece) and its switch is ("on", c)."""
    out = [[(("on", c), 1) for c in range(3)]]
    for c in range(3):
        for r in proof_rules(circuit):
            out.append([(("on", c), 0)] + [(a if a[0] == "x" else (c, a), b) for a, b in r])
    for v in range(circuit.n):
        for c, d in ((0, 1), (0, 2), (1, 2)):
            guard = [(("on", c), 0), (("on", d), 0)]
            out.append(guard + [((d, ("low", v)), 0), ((c, ("low", v)), 1)])
            out.append(guard + [((c, ("high", v)), 0), ((d, ("high", v)), 1)])
    return out


def rules(circuit):
    """The finished machine. Every rule on four pieces is cut in two by one link."""
    out, link = [], 0
    for r in long_rules(circuit):
        if len(r) <= 3:
            out.append(r)
        else:
            out.append([(("link", link), 1)] + r[:2])
            out.append([(("link", link), 0)] + r[2:])
            link += 1
    return out


def holds(rule, state):
    return any(bool(state[a]) == bool(b) for a, b in rule)


def face(circuit, p, q):
    """The written proof with the two settings p and q."""
    n, d = circuit.n, {}
    for v in range(n):
        d["low", v], d["high", v] = p[v] and q[v], p[v] or q[v]
        d["p", v], d["q", v] = p[v], q[v]
    for s, a, b in (("p", p, q), ("q", q, p)):
        for j in range(n + 1):
            for t in (0, 1):
                d["count", s, j, t] = any(a[v] and not b[v] for v in range(j))
    for c in CORNERS:
        wires = circuit.values([d[c, v] for v in range(n)])
        for k in range(len(circuit.gates)):
            d["gate", c, k] = wires[n + k]
    return {a: bool(b) for a, b in d.items()}


class Play:
    """A play of the machine. Every single move is checked against all rules."""

    def __init__(self, circuit, x):
        self.circuit, self.rules = circuit, rules(circuit)
        self.long = long_rules(circuit)
        self.state = {("x", v): bool(x[v]) for v in range(circuit.n)}
        for c in range(3):
            self.state["on", c] = True
            for a, b in face(circuit, x, x).items():
                self.state[c, a] = b
        self.cuts = [r for r in self.long if len(r) > 3]
        for i, r in enumerate(self.cuts):
            self.state["link", i] = not holds(r[:2], self.state)
        self.about = {}
        for r in self.rules:
            for a, _ in r:
                self.about.setdefault(a, []).append(r)
        self.links = {}
        for i, r in enumerate(self.cuts):
            for a, _ in r:
                self.links.setdefault(a, []).append(i)
        self.moves, self.visible = 0, 0
        assert all(holds(r, self.state) for r in self.rules)

    def reading(self):
        return [self.state["x", v] for v in range(self.circuit.n)]

    def can(self, a):
        """May the piece a be moved now?"""
        self.state[a] = not self.state[a]
        ok = all(holds(r, self.state) for r in self.about[a])
        self.state[a] = not self.state[a]
        return ok

    def push(self, a):
        """Move one piece. All rules about it have to hold afterwards."""
        assert self.can(a), a
        self.state[a] = not self.state[a]
        self.moves += 1
        self.visible += a[0] == "x"

    def put(self, a, b):
        """Put the piece a in place b. Links that are in the way are moved first."""
        if self.state[a] == bool(b):
            return
        for i in self.links.get(a, ()):
            r = self.cuts[i]
            self.state[a] = bool(b)
            first, second = holds(r[:2], self.state), holds(r[2:], self.state)
            self.state[a] = not b
            now = self.state["link", i]
            if now and not second:
                self.push(("link", i))
            elif not now and not first:
                self.push(("link", i))
        self.push(a)

    def write(self, c, p, q):
        """Write the face between p and q in copy c, which is off."""
        assert not self.state["on", c]
        for a, b in face(self.circuit, p, q).items():
            self.put((c, a), b)

    def settle(self):
        """Go to the state in which copy 0 is on with the setting itself and the other copies are off."""
        x = self.reading()
        on = [c for c in range(3) if self.state["on", c]]
        if on == [0]:
            p = [self.state[0, ("p", v)] for v in range(self.circuit.n)]
            q = [self.state[0, ("q", v)] for v in range(self.circuit.n)]
            self.write(1, p, q)
            self.put(("on", 1), 1)
        self.put(("on", 0), 0)
        self.write(0, x, x)
        self.put(("on", 0), 1)
        for c in (1, 2):
            self.put(("on", c), 0)

    def flip(self, v):
        """Play one legal flip of the visible switch v from any legal state."""
        x = self.reading()
        y = [b ^ (i == v) for i, b in enumerate(x)]
        assert self.circuit.accepts(y)
        self.settle()
        self.write(1, x, y)
        self.put(("on", 1), 1)
        self.put(("on", 0), 0)
        self.put(("x", v), y[v])


# Loops in a small model. A face is a pair (low, high) of bit masks and a setting is a bit mask.

def faces(legal, n, most=2):
    """All faces of dimension at most `most` whose corners are legal."""
    out = []
    for low in range(1 << n):
        free = [1 << i for i in range(n) if not low >> i & 1]
        for k in range(most + 1):
            for up in itertools.combinations(free, k):
                corners = [low + sum(s) for j in range(k + 1) for s in itertools.combinations(up, j)]
                if all(c in legal for c in corners):
                    out.append((low, low + sum(up)))
    return out


def inside(f, g):
    return g[0] & f[0] == g[0] and f[1] & g[1] == f[1]


def machine_moves(legal, n, copies, blank=True):
    """Moves of the machine in which a stored face is one piece of data.

    A copy is (on, face). With `blank` a copy that is off holds nothing or a face, and it is erased before
    something else is written. Without it a copy that is off holds nothing. The result maps a state to a list of
    (part, next state)."""
    stock = faces(legal, n)

    def ok(s):
        on = [f for a, f in s[1:] if a]
        return bool(on) and all(inside(a, b) for a, b in zip(on, on[1:])) and \
            on[0][0] & s[0] == on[0][0] and s[0] & on[0][1] == s[0]

    def near(s):
        for i in range(n):
            yield ("x", i), (s[0] ^ 1 << i,) + s[1:]
        for c in range(1, copies + 1):
            on, f = s[c]
            if blank:
                news = [] if f is None else [(("on", c), (not on, f))]
                if not on:
                    news += [(("face", c), (False, g)) for g in (stock if f is None else [None])]
            else:
                news = [(("on", c), (False, None))] if on else [(("on", c), (True, g)) for g in stock]
            for part, new in news:
                yield part, s[:c] + (new,) + s[c + 1:]

    start = [(x,) + ((True, (x, x)),) * copies for x in sorted(legal)]
    table, stack = {}, list(start)
    while stack:
        s = stack.pop()
        if s in table:
            continue
        table[s] = [(part, t) for part, t in near(s) if ok(t)]
        stack += [t for _, t in table[s] if t not in table]
    return table


def puzzle_moves(legal, n):
    return {x: [(i, x ^ 1 << i) for i in range(n) if x ^ 1 << i in legal] for x in legal}


def count_loops(table):
    """The number of components and the number of independent loops.

    Every square of two moves of different parts is filled, and loops are counted modulo 2."""
    index = {s: i for i, s in enumerate(table)}
    parent = {}
    parts = 0
    for root in table:
        if root in parent:
            continue
        parts += 1
        parent[root] = root
        stack = [root]
        while stack:
            s = stack.pop()
            for _, t in table[s]:
                if t not in parent:
                    parent[t] = s
                    stack.append(t)
    number, free = {}, 0
    for s in table:
        for _, t in table[s]:
            i, j = index[s], index[t]
            if i < j:
                if parent[s] is t or parent[t] is s or parent[s] == t or parent[t] == s:
                    number[i, j] = 0
                else:
                    number[i, j] = 1 << free
                    free += 1

    def code(s, t):
        i, j = index[s], index[t]
        return number[(i, j) if i < j else (j, i)]

    pivots, rank = {}, 0
    for s, out in table.items():
        for (a, t), (b, u) in itertools.combinations(out, 2):
            if a == b:
                continue
            for c, z in table[t]:
                if c == b and any(z == w for d, w in table[u] if d == a):
                    if index[s] < min(index[t], index[u], index[z]):
                        r = code(s, t) ^ code(t, z) ^ code(s, u) ^ code(u, z)
                        while r:
                            top = r.bit_length()
                            if top not in pivots:
                                pivots[top] = r
                                rank += 1
                                break
                            r ^= pivots[top]
    return parts, free - rank


def dimacs(circuit):
    """The machine in the usual text form. Visible switches are the variables 1 to n."""
    out, number = rules(circuit), {("x", v): v + 1 for v in range(circuit.n)}
    for r in out:
        for a, _ in r:
            number.setdefault(a, len(number) + 1)
    lines = ["p cnf %d %d" % (len(number), len(out))]
    lines += [" ".join(str(number[a] if b else -number[a]) for a, b in r) + " 0" for r in out]
    return "\n".join(lines)


if __name__ == "__main__":
    if sys.argv[1:] == ["dimacs"]:
        # At least one of two switches is on.
        print(dimacs(Circuit(2, [(0, 0), (1, 1), (2, 3)], 4)))
    else:
        full = {0, 1, 2, 3}
        print("full square, puzzle", count_loops(puzzle_moves(full, 2)))
        for copies in (2, 3):
            print("full square,", copies, "copies", count_loops(machine_moves(full, 2, copies)))

"""n straight bars, no hidden one, that realize any given rule on n >= 4 switches.

A place of bar j is L*b + m.  The block b < 2**n names a setting (swap bits j and n-1 of b),
so the upper half of the track is exactly the blocks whose setting has switch j on.
The mode m < L = 3*n*n names a direction i and a runner k by m = 3*(n*i + k) + 1.
Modes of the other two kinds of remainder are silent.  See research/bars/every_rule_bars.md.

    python -B every_rule_bars.py 4 0001 0010 0100 1000       print size and a play
"""
import sys


def swap(n, j, b):
    """Exchange the bits j and n-1 of b."""
    if (b >> j ^ b >> (n - 1)) & 1:
        b ^= 1 << j
        if j != n - 1:
            b ^= 1 << (n - 1)
    return b


class Kit:
    """Fixed tracks for n switches.  Only the contacts depend on the rule."""

    def __init__(self, n, allowed):
        self.n, self.allowed = n, frozenset(allowed)
        self.L = 3 * n * n
        self.size = self.L << n
        self.cut = self.size // 2

    def place(self, j, s, m):
        return self.L * swap(self.n, j, s) + m

    def label(self, j, p):
        return swap(self.n, j, p // self.L), p % self.L

    def same(self, s, m, t, l):
        """Two labels agree: near modes, and one setting or the two ends of the named edge."""
        if s not in self.allowed or t not in self.allowed or abs(m - l) > 1:
            return False
        block = 3 * self.n
        return s == t or (m // block == l // block and s ^ t == 1 << (m // block))

    def calls(self, s, m):
        """The runner named by a label, with the other end of its edge, or None."""
        if m % 3 != 1 or s not in self.allowed:
            return None
        i, k = divmod(m // 3, self.n)
        t = s ^ (1 << i)
        return (k, t) if t in self.allowed else None

    def free(self, j, p, k, q):
        """Bar j at p calls bar k, and q lies in the stretch of k between the two blocks."""
        s, m = self.label(j, p)
        c = self.calls(s, m)
        if c is None or c[0] != k:
            return False
        a, b = sorted((swap(self.n, k, s), swap(self.n, k, c[1])))
        return a <= q // self.L <= b

    def ok(self, j, p, k, q):
        return (self.same(*self.label(j, p), *self.label(k, q))
                or self.free(j, p, k, q) or self.free(k, q, j, p))


def play(kit, s, i):
    """Poses of a play that changes switch i, from all bars at (s, 0) to all at (t, 0)."""
    n, t = kit.n, s ^ (1 << i)
    at = [kit.place(j, s, 0) for j in range(n)]
    out = [tuple(at)]

    def go(j, goal):
        while at[j] != goal:
            at[j] += 1 if goal > at[j] else -1
            out.append(tuple(at))

    def tune(m):
        while True:
            now = at[0] % kit.L
            if now == m:
                return
            for j in range(n):
                go(j, at[j] + (1 if m > now else -1))

    for k in range(n):
        m = 3 * (n * i + k) + 1
        tune(m)
        go(k, kit.place(k, t, m))
    tune(0)
    return out


if __name__ == "__main__":
    n = int(sys.argv[1])
    kit = Kit(n, [int(w, 2) for w in sys.argv[2:]])
    print(n, "bars with", kit.size, "places each, cut in the middle")
    for s in sorted(kit.allowed):
        for i in range(n):
            if s ^ (1 << i) in kit.allowed and s >> i & 1 == 0:
                a = play(kit, s, i)
                good = all(kit.ok(j, p[j], k, p[k]) for p in a
                           for j in range(n) for k in range(j))
                print(format(s, f"0{n}b"), "->", format(s ^ 1 << i, f"0{n}b"),
                      len(a) - 1, "steps, all poses legal:", good)

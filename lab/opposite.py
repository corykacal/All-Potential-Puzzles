"""Infer the least language consistent with positive opposite-scan examples."""
from dataclasses import dataclass
from itertools import chain

if __package__:
    from . import fixed_v as v
else:
    import fixed_v as v


@dataclass(frozen=True)
class Rule:
    """One start and one target. An undefined transition is a permanent failure."""
    n: int
    rows: dict
    start: int
    goal: int

    def __post_init__(self):
        def valid(state):
            return type(state) is int and 0 <= state < self.n
        if type(self.n) is not int or not valid(self.start) or not valid(self.goal):
            raise ValueError("Need numbered states and one initial and final state")
        for row in self.rows.values():
            targets = [j for j in row if j is not None]
            if (len(row) != self.n or not all(map(valid, targets)) or
                    len(set(targets)) != len(targets)):
                raise ValueError("Each letter must be a partial injection")

    def accepts(self, word):
        q = self.start
        for letter in word:
            if q is None:
                return False
            q = self.rows[letter][q]
        return q == self.goal

    def compile(self):
        """Live steps preserve the suffix. Only failed steps accumulate history."""
        code = ['00'+s for s in v.full_code(self.n)]
        bad = '01'
        commands = {}
        for letter, row in self.rows.items():
            tags = iter(v.full_code(1+row.count(None)))
            pairs = [(bad, bad+next(tags))]
            for state, target in enumerate(row):
                pairs.append((code[state], bad+next(tags) if target is None else code[target]))
            spare = ['1'+s for s in v.full_code(len(pairs))]
            commands[letter] = tuple(chain.from_iterable(
                v.swap(pair[side], z) for side in (0, 1) for pair, z in zip(pairs, spare)))
        def marker(q):
            return v.swap(code[q]+'0', code[q]+'1')
        return Probe(commands, marker(self.start), marker(self.goal))


@dataclass(frozen=True)
class Probe:
    commands: dict
    initial: tuple
    final: tuple

    def word(self, letters):
        t = tuple(chain.from_iterable(self.commands[x] for x in letters))
        return v.inverse(t) + self.initial + t + self.final


def infer(positive, negative=(), alphabet=()):
    """Fold positive paths in both directions. Report a forced negative if any."""
    yes = list(map(tuple, positive))
    no = list(map(tuple, negative))
    symbols = tuple(dict.fromkeys(chain(alphabet, *yes, *no)))
    parent = [0, 1]

    def root(i):
        while i != parent[i]:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    def merge(i, j):
        i, j = root(i), root(j)
        if i == j:
            return False
        parent[max(i, j)] = min(i, j)
        return True

    edges = []
    for w in yes:
        s = 0
        for a in w:
            t = len(parent)
            parent.append(t)
            edges.append((s, a, t))
            s = t
        merge(s, 1)
    changed = True
    while changed:
        changed = False
        seen = {}
        for s, a, t in edges:
            for sign, i, j in ((1, s, t), (-1, t, s)):
                other = seen.setdefault((sign, a, root(i)), j)
                changed |= merge(other, j)
    ids = {q: i for i, q in enumerate(sorted({root(i) for i in range(len(parent))}))}
    rows = {a: [None]*len(ids) for a in symbols}
    for s, a, t in edges:
        rows[a][ids[root(s)]] = ids[root(t)]
    result = Rule(len(ids), {a: tuple(r) for a, r in rows.items()}, ids[root(0)], ids[root(1)])
    for w in no:
        if result.accepts(w):
            raise ValueError(f"Required failure {w!r} is forced by the positive examples")
    return result


if __name__ == '__main__':
    r = infer(['ab', 'cb', 'ad'])
    print('states', r.n, 'from', r.start, 'to', r.goal, r.rows)
    p = r.compile()
    for w in ('cd', 'dc', 'abad'):
        print(w, r.accepts(w), 'moved rows', sum(i != j for i, j in v.table(p.word(w))))

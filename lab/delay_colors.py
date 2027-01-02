"""Optimal finite permutation devices for a bounded word length.

See research/boards/delay_colors.md. Every state reports one hashable color.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import groupby
from math import comb


def _partition(keys):
    """Label a block by the first state in it."""
    first = {}
    return tuple(first.setdefault(k, q) for q, k in enumerate(keys))


def _step(counts, rows, coarse):
    """Keep the old slots and satisfy all incoming injections independently."""
    needs = Counter()
    for p, count in counts.items():
        needs[coarse[p]] += count
    for row in rows.values():
        incoming = Counter()
        for p, count in counts.items():
            incoming[coarse[row[p]]] += count
        for q, count in incoming.items():
            needs[q] = max(needs[q], count)
    return needs


@dataclass(frozen=True)
class Machine:
    """Complete transitions with states numbered from zero, one row per letter."""
    colors: tuple
    rows: dict
    start: int = 0

    def __post_init__(self):
        colors = tuple(self.colors)
        rows = {a: tuple(row) for a, row in self.rows.items()}
        object.__setattr__(self, 'colors', colors)
        object.__setattr__(self, 'rows', rows)

        def valid(q):
            return type(q) is int and 0 <= q < len(colors)

        if not valid(self.start):
            raise ValueError("Need a valid initial state")
        if any(len(r) != len(colors) or not all(map(valid, r)) for r in rows.values()):
            raise ValueError("Need one valid destination per state per letter")
        for color in colors:
            hash(color)

    def read(self, word):
        q = self.start
        for a in word:
            q = self.rows[a][q]
        return self.colors[q]

    def _layers(self, horizon):
        if type(horizon) is not int or horizon < 0:
            raise ValueError("The horizon must be a nonnegative integer")
        levels = [_partition(self.colors)]
        for _ in range(horizon):
            old = levels[-1]
            new = _partition((old[q], *(old[r[q]] for r in self.rows.values()))
                             for q in range(len(old)))
            if new == old:
                break
            levels.append(new)

        counts = Counter({levels[-1][self.start]: 1})
        yield counts, levels[-1]
        for t in reversed(range(horizon)):
            coarse = levels[min(t, len(levels)-1)]
            counts = _step(counts, self.rows, coarse)
            yield counts, coarse

    def minimum(self, horizon):
        """Return the simultaneous minimum for each color without building slots."""
        for counts, _ in self._layers(horizon):
            pass
        return {self.colors[p]: m for p, m in counts.items()}

    def degree(self):
        """Growth of minimum total slots, 0 for bounded, None for exponential."""
        # The stable partition is reached in at most len(colors) refinements.
        _, part = next(self._layers(len(self.colors)))
        edges = {p: {part[row[p]] for row in self.rows.values()} for p in set(part)}

        def reachable(q):
            seen = {q}
            todo = [q]
            while todo:
                for r in edges[todo.pop()]:
                    if r not in seen:
                        seen.add(r)
                        todo.append(r)
            return seen

        live = reachable(part[self.start])
        after = {p: reachable(p) for p in live}
        # Reachable sets agree exactly within a strongly connected component.
        # Their sizes decrease strictly along edges between components.
        degree = {}
        for p in sorted(live, key=lambda q: -len(after[q])):
            if p in degree:
                continue
            component = {q for q in live if after[p] == after[q]}
            power = 0
            for row in self.rows.values():
                incoming = defaultdict(set)
                for q in live:
                    r = part[row[q]]
                    if r in component:
                        incoming[r].add(q)
                for sources in incoming.values():
                    internal = len(sources & component)
                    if internal > 1:
                        return None
                    for q in sources - component:
                        power = max(power, degree[q]+internal)
            degree.update(dict.fromkeys(component, power))
        return max(degree.values())

    def compile(self, horizon):
        """Construct a smallest color-equivalent permutation machine through horizon."""
        layers = self._layers(horizon)
        first, _ = next(layers)
        labels = list(first)
        rows = {a: [] for a in self.rows}
        for needs, coarse in layers:
            old = labels
            labels = [coarse[p] for p in old]
            retained = Counter(labels)
            for p, need in needs.items():
                labels.extend([p]*(need-retained[p]))

            # Already filled sources are an initial segment. At this step only
            # the sources reached for the first time at the preceding layer act.
            for a, row in rows.items():
                used = set(row)
                free = defaultdict(list)
                for i, block in enumerate(labels):
                    if i not in used:
                        free[block].append(i)
                for i in range(len(row), len(old)):
                    target = coarse[self.rows[a][old[i]]]
                    row.append(free[target].pop())

        slots = set(range(len(labels)))
        for row in rows.values():
            row.extend(sorted(slots.difference(row)))
        return Machine(tuple(self.colors[p] for p in labels), rows)


def ending():
    """Two colors. Green if the latest input is 1, otherwise red."""
    return Machine(('red', 'green'), {'0': (0, 0), '1': (1, 1)})


def subsequence(pattern, alphabet):
    """Report green once the pattern has occurred in order, with gaps allowed."""
    pattern = tuple(pattern)
    alphabet = tuple(alphabet)
    if not pattern or set(pattern).difference(alphabet):
        raise ValueError("Need a nonempty pattern over the alphabet")
    d = len(pattern)
    return Machine(('red',)*d + ('green',),
                   {a: tuple(i+int(c == a) for i, c in enumerate(pattern))+(d,)
                    for a in alphabet})


def run_counts(pattern, horizon):
    """Closed form for a nonempty subsequence test, without building the machine."""
    pattern = tuple(pattern)
    if not pattern or type(horizon) is not int or horizon < 0:
        raise ValueError("Need a nonempty pattern and a nonnegative integer horizon")
    gap = horizon-len(pattern)
    if gap < 0:
        return {'red': 1}
    runs = [sum(1 for _ in group) for _, group in groupby(pattern)]
    return {'red': sum(length*comb(gap+j, j) for j, length in enumerate(runs)),
            'green': comb(gap+len(runs), len(runs))}


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('horizon', type=int)
    parser.add_argument('--pattern', help='test this subsequence instead of the last bit')
    args = parser.parse_args()
    if args.pattern is None:
        print(ending().minimum(args.horizon))
    else:
        print(run_counts(args.pattern, args.horizon))

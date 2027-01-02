"""Count paths of a restricted NFA by a four-pass word in Thompson's V.

Rows for a letter list the destination tuple at each state. Repeated
destinations denote distinct edges. See research/words/run_fork.md.
"""
from dataclasses import dataclass
from itertools import chain, product

if __package__:
    from . import fixed_v as v
else:
    import fixed_v as v


def _join(parts):
    return tuple(chain.from_iterable(parts))


@dataclass
class Fork:
    steps: dict
    marker: tuple
    guard: tuple

    def probe(self, word):
        """Right action. Loops contract exactly when there is no accepting path."""
        run = _join(self.steps[a] for a in word)
        return (v.inverse(run) + self.marker + run + self.guard) * 2

    def count(self, word):
        """Read the reduced table of the probe. Count individual accepting runs."""
        moved = sum(u != w for u, w in v.table(self.probe(word)))
        if moved % 4:
            raise ArithmeticError("Incomplete set of marked cylinders")
        return moved // 4


def _check(rows, *groups):
    rows = {a: tuple(tuple(d) for d in row) for a, row in rows.items()}
    n = len(next(iter(rows.values()), ()))
    if not n or any(len(row) != n for row in rows.values()):
        raise ValueError("Need a nonempty alphabet and equal positive row lengths")
    groups = tuple(map(frozenset, groups))
    for s in chain(*groups, *(d for row in rows.values() for d in row)):
        if type(s) is not int or not 0 <= s < n:
            raise ValueError("State outside 0..n-1")
    return n, rows, *groups


def compile_nfa(rows, reading, initial, accepting):
    """Compile an epsilon-free NFA on 0..n-1 with reading states R.

    Every R has at most one incoming edge per letter. Every other
    state has at most one outgoing edge per letter, always outside R.
    Missing transitions enter an implicit rejecting sink.
    """
    n, rows, reading, initial, accepting = _check(rows, reading, initial, accepting)

    def cell(copy, s, displaced=0):
        # Terminal zeros prevent merging moved sibling rows in the readout.
        return f'0{copy}{displaced}{s:0{n.bit_length()}b}0'

    marker = _join(v.swap(cell(0, s), cell(1, s)) for s in sorted(initial))
    guard = _join(v.swap(cell(c, s), cell(c, s, 1))
                  for c in range(2) for s in sorted(accepting))
    steps = {}
    for a, row in rows.items():
        row = tuple(d or (n,) for d in row) + ((n,),)
        incoming = [0] * (n+1)
        for s, dest in enumerate(row):
            if s not in reading and (len(dest) != 1 or dest[0] in reading):
                raise ValueError("A writing state cannot branch or return to reading")
            for t in dest:
                incoming[t] += 1
        if any(incoming[s] > 1 for s in reading):
            raise ValueError("Two edges enter one reading state on the same letter")

        width = max(1, (sum(incoming)-1).bit_length())
        before, after = [], []
        used = [0] * (n+1)
        edge = 0
        for s, dest in enumerate(row):
            for out, t in zip(v.full_code(len(dest)), dest):
                tag = '' if incoming[t] == 1 else f'{used[t]:0{(incoming[t]-1).bit_length()}b}0'
                used[t] += 1
                for c in range(2):
                    spare = f'1{c}{edge:0{width}b}'
                    before.append(v.swap(cell(c, s)+out, spare))
                    after.append(v.swap(spare, cell(c, t)+tag))
                edge += 1
        steps[a] = _join(before + after)
    return Fork(steps, marker, guard)


def _reach(starts, successors):
    found = set(starts)
    queue = list(found)
    for s in queue:
        for t in successors(s):
            if t not in found:
                found.add(t)
                queue.append(t)
    return found


def normalize(rows, initial, accepting):
    """Return arguments for compile_nfa preserving all accepting counts.

    Reject superlinear ambiguity. The construction can be very large.
    Use compile_nfa directly if a reading/writing partition is given.
    """
    n, rows, initial, accepting = _check(rows, initial, accepting)
    succ = [set(chain.from_iterable(r[s] for r in rows.values())) for s in range(n)]
    pred = [set() for _ in range(n)]
    for s, targets in enumerate(succ):
        for t in targets:
            pred[t].add(s)
    useful = _reach(initial, succ.__getitem__) & _reach(accepting, pred.__getitem__)
    forward = {s: _reach([s], succ.__getitem__) & useful for s in useful}
    for row in rows.values():
        for s in useful:
            seen = set()
            for t in row[s]:
                if t in seen and s in forward.get(t, ()):
                    raise ValueError("Superlinear ambiguity from parallel edges on a cycle")
                seen.add(t)

    # Weber-Seidl IDA. Parallel edges outside cycles only multiply
    # ambiguity by a bounded factor. Retain them in the later counts.
    def triples(z):
        for row in rows.values():
            yield from product(*(useful.intersection(row[s]) for s in z))

    writing, pump_starts = set(), set()
    for p in useful:
        for q in forward[p] - {p}:
            if (p, q, q) in _reach([(p, p, q)], triples):
                writing.update(forward[q])
                pump_starts.add(p)
    if writing & pump_starts:
        raise ValueError("Superlinear ambiguity from two consecutive pumps")
    reading = useful - writing

    out = {a: [] for a in rows}
    left, starts, ends = set(), set(), set()

    def allocate():
        i = len(next(iter(out.values())))
        for row in out.values():
            row.append([])
        return i

    def thresholds(block, src, dst, reverse=False):
        """Bounded-count vector machine. Optionally read words backwards."""
        if not (block & src and block & dst):
            return []
        source, target = (dst, src) if reverse else (src, dst)
        first = tuple(int(s in block & source) for s in range(n))
        states, ids, arcs, scores = [first], {first: 0}, [], []
        for z in states:
            scores.append(sum(z[s] for s in target))
            for a, row in rows.items():
                y = [0]*n
                for s in block:
                    for t in row[s]:
                        if t in block:
                            if reverse:
                                y[s] += z[t]
                            else:
                                y[t] += z[s]
                y = tuple(y)
                if y not in ids:
                    ids[y] = len(states)
                    states.append(y)
                arcs.append((a, ids[z], ids[y]))
        result = []
        for k in range(1, max(scores)+1):
            nodes = [allocate() for _ in states]
            yes = {i for i, x in zip(nodes, scores) if x >= k}
            for a, i, j in arcs:
                if reverse:
                    i, j = j, i
                out[a][nodes[i]].append(nodes[j])
            if reverse:
                left.update(nodes)
                starts.update(yes)
            else:
                ends.update(yes)
            result.append(nodes[0])
        return result

    for block in (reading, writing):
        starts.update(thresholds(block, initial, accepting))
    for a, row in rows.items():
        for s in sorted(reading):
            for t in row[s]:
                if t in writing:
                    before = thresholds(reading, initial, {s}, reverse=True)
                    after = thresholds(writing, {t}, accepting)
                    for x in before:
                        out[a][x].extend(after)
    if not next(iter(out.values())):
        allocate()
    return out, left, starts, ends


def nth_last(k):
    """Unambiguous machine for the kth bit from the right being 1."""
    if type(k) is not int or k < 1:
        raise ValueError("Expected a positive distance")
    tail = tuple((s+1,) for s in range(1, k)) + ((),)
    return compile_nfa({'0': ((0,),)+tail, '1': ((0, 1),)+tail}, {0}, {0}, {k})


if __name__ == '__main__':
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('k', type=int)
    cli.add_argument('bits', nargs='+')
    args = cli.parse_args()
    engine = nth_last(args.k)
    for bits in args.bits:
        print(bits, "accepting runs", engine.count(bits), "letters", len(engine.probe(bits)))

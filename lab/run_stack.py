"""Compile bracket tests to two passes in Thompson V, four with a DFA filter.

See research/words/run_stack.md. Inputs can be arbitrary hashable letters.
"""
from dataclasses import dataclass
from itertools import chain

if __package__:
    from . import fixed_v as v
    from .run_marker import compile_dfa
else:
    import fixed_v as v
    from run_marker import compile_dfa


def _join(words):
    return tuple(chain.from_iterable(words))


def _extend(root, rules):
    """Extend disjoint source and image lists using a temporary copy per rule."""
    temp = tuple(root+'1'+s for s in v.full_code(len(rules)))
    before = _join(v.swap(a, t) for (a, _), t in zip(rules, temp))
    after = _join(v.swap(t, b) for (_, b), t in zip(rules, temp))
    return before + after


@dataclass(frozen=True)
class StackProgram:
    commands: dict
    marker: tuple
    guard: tuple
    returns: bool

    def stream(self, word):
        return _join(self.commands[x] for x in word)

    def probe(self, word):
        """A successful pure stack test returns the initial marker exactly."""
        t = self.stream(word)
        if self.returns:
            return v.inverse(t) + self.marker + t + self.marker
        return (v.inverse(t) + self.marker + t + self.guard) * 2


def intersect(*programs):
    """Conjoin stack or DFA probes with the same alphabet on disjoint regions.

    On root+0 act by the original prefix table. The extension of a command
    can also move root+1. The initial marker fixes that whole reserve.
    """
    if len(programs) == 1:
        return programs[0]
    if not programs:
        raise ValueError("Need at least one program")
    keys = programs[0].commands.keys()
    if any(keys != p.commands.keys() for p in programs):
        raise ValueError("All programs need the same alphabet")

    def local(root, word):
        rules = [(root+'0'+a, root+'0'+b) for a, b in v.table(word) if a != b]
        return _extend(root, rules) if rules else ()

    def local_flip(root, word):
        rows = dict(v.table(word))
        if any(rows.get(b) != a for a, b in rows.items()):
            raise ValueError("Expect a table of disjoint exchanges")
        return _join(v.swap(root+'0'+a, root+'0'+b) for a, b in rows.items() if a < b)

    regions = tuple(zip(v.full_code(len(programs)), programs))
    commands = {a: _join(local(root, p.commands[a]) for root, p in regions) for a in keys}
    marker = _join(local_flip(root, p.marker) for root, p in regions)
    guard = _join(local_flip(root, p.guard) for root, p in regions)
    returns = all(getattr(p, 'returns', False) for p in programs)
    return StackProgram(commands, marker, guard, returns)


def compile_stack(pairs, *, neutral=()):
    """Map distinct opening letters to their closers. Neutrals leave the stack alone.

    Use intersect() to add a run_marker.compile_dfa program on the same alphabet.
    """
    pairs = dict(pairs)
    neutral = tuple(neutral)
    letters = (*pairs, *pairs.values(), *neutral)
    if not pairs or len(set(letters)) != len(letters):
        raise ValueError("Need at least one pair and distinct symbols")
    active, bad = '00', '01'
    bottom, *tags = v.full_code(len(pairs)+1)
    start = active+bottom
    marker = v.swap(start+'0', start+'1')

    # The guard displaces all nonempty configurations and all failed runs.
    sources = [bad] + [active+t for t in tags]
    spare = v.full_code(len(sources))
    guard = _join(v.swap(x, '1'+y) for x, y in zip(sources, spare))

    commands = dict.fromkeys(neutral, ())
    for (op, cl), tag in zip(pairs.items(), tags):
        commands[op] = _extend('', [(active, active+tag), (bad, bad+'1')])
        rules = [(active+tag, active), (bad, bad+'1')]
        rules.extend((active+t, bad+'0'+t) for t in (bottom, *tags) if t != tag)
        commands[cl] = _extend('', rules)
    return StackProgram(commands, marker, guard, True)


def certify(stack, n, transitions, start, accepting):
    """Two-pass check of an annotated stack word and a DFA state trace.

    Supply (letter, source) at each input position, followed by (final,).
    Exactly one terminal annotation at the end is part of the input format.
    """
    if not stack.returns:
        raise ValueError("Need a stack program with a return test")
    rows = {x: tuple(row) for x, row in transitions.items()}
    accepting = frozenset(accepting)
    if rows.keys() != stack.commands.keys():
        raise ValueError("State trace and stack need the same alphabet")
    dfa = compile_dfa(n, rows, start, accepting)
    active = tuple('0'+x for x in dfa.active)
    bad = '01'

    def trace(source, dest):
        rules = [(x, active[dest] if i == source else bad+'0'+x)
                 for i, x in enumerate(active)]
        return _extend('', rules + [(bad, bad+'1')])

    state, lifted = {}, {}
    for a, row in rows.items():
        for i, j in enumerate(row):
            state[a, i] = trace(i, j)
            lifted[a, i] = stack.commands[a]
    for i in range(n):
        state[i,] = trace(i if i in accepting else None, start)
        lifted[i,] = ()
    marker = v.swap(active[start]+'0', active[start]+'1')
    sources = [bad] + [x for i, x in enumerate(active) if i != start]
    guard = _join(v.swap(x, '10'+t) for x, t in zip(sources, v.full_code(n)))
    return intersect(StackProgram(lifted, stack.marker, stack.guard, True),
                     StackProgram(state, marker, guard, True))


if __name__ == '__main__':
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('inputs', nargs='+', help="Use (), [] and neutral .")
    args = parser.parse_args()
    engine = compile_stack({'(': ')', '[': ']'}, neutral='.')
    for s in args.inputs:
        if set(s) - engine.commands.keys():
            parser.error("Use only (), [] and .")
        word = engine.probe(s)
        print(repr(s), 'contracts', v.table(word) == (('', ''),), 'letters', len(word))

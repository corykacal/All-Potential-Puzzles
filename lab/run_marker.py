"""Compile a DFA to repeated fixed substitutions and a loop in Thompson V."""
from dataclasses import dataclass

if __package__:
    from . import fixed_v as v
else:
    import fixed_v as v


@dataclass(frozen=True)
class Program:
    commands: dict
    marker: tuple
    guard: tuple
    active: tuple
    spare: tuple
    tags: dict

    def stream(self, word):
        return tuple(x for letter in word for x in self.commands[letter])

    def probe(self, word):
        """Input can be a one-shot iterator. No automaton state is evaluated."""
        t = self.stream(word)
        return (v.inverse(t) + self.marker + t + self.guard) * 2


def compile_dfa(n, transitions, start, accepting):
    """States are 0,...,n-1. Each input symbol maps to its vector of successors."""
    accepting = tuple(accepting)
    if type(n) is not int or n < 1:
        raise ValueError("Expected a positive state count")

    def check(indices):
        if any(type(i) is not int or not 0 <= i < n for i in indices):
            raise ValueError("State outside the machine")

    check((start, *accepting))
    width = max(1, (n-1).bit_length())
    labels = tuple(format(i, f'0{width}b') for i in range(n))
    active = tuple('0'+x for x in labels)
    spare = tuple('1'+x for x in labels)
    flip = tuple(v.swap(a, b) for a, b in zip(active, spare))
    move = tuple(x for w in flip for x in w)
    marker = v.swap(active[start]+'0', active[start]+'1')
    guard = tuple(x for i, w in enumerate(flip) if i not in accepting for x in w)
    commands, tags = {}, {}
    for letter, row in transitions.items():
        f = tuple(row)
        if len(f) != n:
            raise ValueError("Every symbol needs a total transition")
        check(f)
        incoming = [[] for _ in range(n)]
        for i, j in enumerate(f):
            incoming[j].append(i)
        addresses = [None]*n
        for fiber in incoming:
            if fiber:
                for i, tag in zip(fiber, v.full_code(len(fiber))):
                    addresses[i] = tag
        tags[letter] = tuple(addresses)
        commands[letter] = move + tuple(
            x for i, j in enumerate(f) for x in v.swap(spare[i], active[j]+addresses[i]))
    return Program(commands, marker, guard, active, spare, tags)

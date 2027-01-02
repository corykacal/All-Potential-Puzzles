"""Compile simultaneous loop comparisons into finite alternatives of orbit tests.

Words are sequences of signed nonzero integers. See research/words/power_words.md.
"""


from collections import Counter


def _reduce(word):
    result = []
    for x in word:
        if type(x) is not int or x == 0:
            raise ValueError("Use signed nonzero integers as probes")
        if result and result[-1] == -x:
            result.pop()
        else:
            result.append(x)
    return tuple(result)


def _slide(words, x):
    return tuple(_reduce((-x,)+w+(x,)) for w in words)


def _center(words):
    """Lexicographic length minimum. All entries here are nonempty and reduced."""
    size = sum(map(len, words))
    for _ in range(size+1):
        old = tuple(map(len, words))
        counts = Counter(x for w in words for x in (w[0], -w[-1]))
        for x, n in counts.items():
            if n >= len(words):
                step = _slide(words, x)
                if n > len(words) or tuple(map(len, step)) < old:
                    words = step
                    break
        else:
            break
    else:
        raise AssertionError("Length descent exceeded its bound")

    anchor = min(words, key=len)
    if all(_reduce(anchor+w) == _reduce(w+anchor) for w in words):
        return words, anchor

    # Select the first point of the segment along the first entry's axis.
    for _ in range(size+1):
        step = _slide(words, -words[0][-1])
        if tuple(map(len, step)) != old:
            return words, ()
        words = step
    raise AssertionError("A noncommuting pair cannot have an infinite overlap")


def _pair(left, right):
    """All occurrences must respect one sign-preserving bijection on supports."""
    forward, backward = {}, {}
    for u, v in zip(left, right):
        if len(u) != len(v):
            return None
        for x, y in zip(u, v):
            if (x < 0) != (y < 0):
                return None
            a, b = abs(x), abs(y)
            if forward.setdefault(a, b) != b or backward.setdefault(b, a) != a:
                return None
    return tuple((a, b) for a, b in forward.items() if a != b)


def alternatives(source, target):
    """Yield alternatives of required pairs. All pairs within one result must match.

    No alternatives means impossible. Different rotations may
    yield the same orbit condition. No orbit solver is used.
    """
    left, right = (tuple(map(_reduce, words)) for words in (source, target))
    if len(left) != len(right) or any(bool(u) != bool(v) for u, v in zip(left, right)):
        return
    active = [(u, v) for u, v in zip(left, right) if u]
    if not active:
        yield ()
        return
    left, right = zip(*active)
    left, cycle = _center(left)
    right, other = _center(right)
    if bool(cycle) != bool(other):
        return
    pairs = _pair(left, right)
    if pairs is not None:
        yield pairs
    for x in cycle[:-1]:
        left = _slide(left, x)
        pairs = _pair(left, right)
        if pairs is not None:
            yield pairs


def possible(source, target, orbit):
    """Decide using a supplied function labeling the equivalence classes."""
    return any(all(orbit(a) == orbit(b) for a, b in pairs)
               for pairs in alternatives(source, target))


if __name__ == "__main__":
    print("Two pairings:", list(alternatives([(1, 2)], [(3, 4)])))
    print("Incompatible:", list(alternatives([(1,), (2,), (1, 2)], [(1,), (2,), (2, 1)])))

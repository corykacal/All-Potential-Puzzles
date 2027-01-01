"""Eight Cups. Exact omission certificates for equal sharing.

Cups have zero-based labels. Public omission certificates use one-based times.
"""

import argparse
from fractions import Fraction
from itertools import permutations


def matching(d, v):
    if d < 1 or not 0 < v < 1 << d:
        raise ValueError("use a nonzero direction fitting the cup labels")
    return tuple((a, a ^ v) for a in range(1 << d) if a < a ^ v)


def trace(d, word, missed=(), amount=32, marked=0):
    """Each missed round disables just the pair containing the marked cup."""
    if d < 1 or not 0 <= marked < 1 << d or not all(1 <= j <= len(word) for j in missed):
        raise ValueError("unknown cup or round")
    cups = [Fraction(0)] * (1 << d)
    cups[marked] = Fraction(amount)
    out = [tuple(cups)]
    for i, v in enumerate(word, 1):
        for a, b in matching(d, v):
            if i not in missed or marked not in (a, b):
                cups[a] = cups[b] = (cups[a] + cups[b]) / 2
        out.append(tuple(cups))
    return out


def _extend(span, v):
    if v not in span:
        span.update([x ^ v for x in span])


def _offer(best, j, path):
    if best[j] is None or (len(path), path) < (len(best[j]), best[j]):
        best[j] = path


def weakest(d, word):
    """Fewest missed pairs spoiling a script, all at one chosen cup.

    An empty witness means the script already fails. Round numbers start at 1.
    """
    if d < 1 or any(not 0 < v < 1 << d for v in word):
        raise ValueError("invalid direction")
    # Vertex i means an omission at round i. Vertex 0 is the source.
    end = len(word) + 1
    best = [()] + [None] * end
    for i in range(end):
        if best[i] is None:
            continue
        span = {0}
        for j in range(i + 1, end):
            if i and word[i - 1] in span:
                break
            if word[j - 1] not in span:
                _offer(best, j, best[i] + (j,))
            _extend(span, word[j - 1])
        else:
            if (i and word[i - 1] not in span) or (not i and len(span) < 1 << d):
                _offer(best, end, best[i])
    return best[end]


def _level(vector, a, b):
    # Rescale by two globally after each pair. Only exact zero tests matter.
    result = [2 * v for v in vector]
    result[a] = result[b] = vector[a] + vector[b]
    return result


def pair_certificate(n, pairs):
    """For arbitrary pairs return shortest fatal omission list and disjoint wins.

    No matching assumptions. The lists of successful step indices come from
    shortest-path distances to the failure vertices, excluding the failure step.
    """
    if n < 2 or any(not 0 <= a < n or not 0 <= b < n or a == b for a, b in pairs):
        raise ValueError("invalid pair")
    m = len(pairs)
    best = [None] * (m + 1)
    # Edges out of the source, tested on a spanning set of initial fills.
    for x in range(n):
        state = [int(j == x) for j in range(n)]
        for i, (a, b) in enumerate(pairs):
            if state[a] != state[b]:
                best[i] = (i + 1,)
            state = _level(state, a, b)
        if len(set(state)) > 1:
            return (), ()
    for i, (a, b) in enumerate(pairs):
        if best[i] is None:
            continue
        state = [0] * n
        state[a], state[b] = 1, -1
        for j in range(i + 1, m):
            u, v = pairs[j]
            if state[u] != state[v]:
                _offer(best, j, best[i] + (j + 1,))
            state = _level(state, u, v)
        if any(state):
            _offer(best, m, best[i])
    depth = len(best[m])
    wins = tuple(tuple(i + 1 for i, w in enumerate(best[:m]) if w and len(w) == t)
                 for t in range(1, depth + 1))
    return best[m], wins


def distinct_rounds(d, faults):
    """Optimal script with no repeated pair. Small finite fields by cyclic shifts."""
    if not 1 <= d <= 10 or faults < 0:
        raise ValueError("constructor supports dimensions 1 through 10 and nonnegative faults")
    n = 1 << d
    length = (faults + 1) * d
    if length >= n:
        raise ValueError("too few distinct pairs")
    for mask in range(n + 1, 2 * n, 2):
        orbit = []
        x = 1
        while True:
            orbit.append(x)
            x <<= 1
            if x & n:
                x ^= mask
            if x == 1:
                break
        if len(orbit) == n - 1:
            return tuple(orbit[:length])
    raise AssertionError("no full cycle")


def census():
    counts = {}
    for word in permutations(range(1, 7)):
        failure = weakest(3, word)
        key = failure if len(failure) == 1 else "safe"
        counts[key] = counts.get(key, 0) + 1
    return counts


def repairs():
    """All closest winning orders to 123456 in adjacent swaps."""
    safe = []
    for word in permutations(range(1, 7)):
        if len(weakest(3, word)) > 1:
            distance = sum(a > b for i, a in enumerate(word) for b in word[i + 1:])
            safe.append((distance, word))
    least = min(safe)[0]
    return least, [word for distance, word in safe if distance == least]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", nargs="?", default="125346")
    parser.add_argument("--miss", type=int, nargs="*", default=[3])
    parser.add_argument("--census", action="store_true")
    args = parser.parse_args()
    if sorted(args.order) != list("123456") or any(i not in range(1, 7) for i in args.miss):
        parser.error("use a permutation of 123456 and round numbers from 1 to 6")
    order = tuple(map(int, args.order))
    for i, row in enumerate(trace(3, order, args.miss)):
        print(i, " ".join(map(str, row)))
    print("Shortest fatal set of missed rounds at cup 0", weakest(3, order))
    if args.census:
        print("One-skip trials", census())
        print("Fewest swaps and all nearest wins", repairs())

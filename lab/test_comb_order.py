"""Exact no-span-cap designs and independent checks for research/words/comb_order.md."""

from itertools import combinations, permutations
from math import prod


def optimal_batches(presses, gaps):
    """Return the optimal batch words. The first entry is used at capacity one."""
    if presses < 1 or gaps < 0:
        raise ValueError("need positive presses and a nonnegative gap count")
    if not gaps:
        return {(0,)*presses}
    t = presses
    low, high_count = divmod(3*t + gaps - 1, t)
    slope = high_count + 1
    digits = [low + ((i+1)*slope // t - i*slope // t) for i in range(t)]
    digits[-1] -= 1
    return {
        tuple(value - 3 + int(i == 0) for i, value in enumerate(ds))
        for ds in (digits, reversed(digits))
    }


def install(batches):
    """Return maximum distinguishable settings and physical comb offsets."""
    offsets = [0]
    capacity = 1
    for count in batches:
        for _ in range(count):
            offsets.append(offsets[-1] + capacity)
        capacity = 2*capacity + offsets[-1]
    return capacity, tuple(offsets)


def design(presses, gaps):
    """Achieve maximum capacity at minimum span. Output size grows with gaps."""
    return min(map(install, optimal_batches(presses, gaps)),
               key=lambda answer: (answer[1][-1], answer[1]))


def spacing_counts(presses, gaps):
    """Number of left-to-right arrays, and count up to reflection."""
    batches = optimal_batches(presses, gaps)
    total = sum(prod(n+1 for n in a[1:]) for a in batches)
    fixed = sum(all(n % 2 == 0 for n in a[1:]) for a in batches)
    return total, (total+fixed)//2


def allocations(t, g):
    """Stars and bars. Includes batches with zero new gaps."""
    for cuts in combinations(range(g+t-1), t-1):
        marks = (-1,) + cuts + (g+t-1,)
        yield tuple(b-a-1 for a, b in zip(marks, marks[1:]))


def test_allocations():
    for presses in range(1, 10):
        for gaps in range(11):
            best, winners = 0, set()
            for a in allocations(presses, gaps):
                c, s = 1, 0
                for count in a:
                    s += count*c
                    c = 2*c + s
                if c > best:
                    best, winners = c, set()
                if c == best:
                    winners.add(a)
            assert winners == optimal_batches(presses, gaps)
            capacity, offsets = design(presses, gaps)
            assert capacity == best and len(offsets) == gaps+1


def readable(offsets, n, presses):
    """Literal replies from integer translations, avoiding the batch recurrence."""
    limit = 1
    for _ in range(presses):
        for count in range(limit+1, n+1):
            for origin in range(1-offsets[-1], count):
                hist = [0]*(len(offsets)+1)
                for stop in range(count):
                    hist[sum(stop >= origin+d for d in offsets)] += 1
                if max(hist) <= limit:
                    break
            else:
                break
        else:
            return True
        limit = count-1
    return limit >= n


def test_actual_replies():
    for t, g in ((1, 5), (2, 2), (3, 2), (3, 3), (3, 5), (4, 2)):
        capacity, offsets = design(t, g)
        assert readable(offsets, capacity, t)
        assert not readable(offsets, capacity+1, t)


def test_ordered_spacings():
    for t, g in ((5, 7), (6, 3), (7, 0), (3, 4), (3, 6)):
        good = set()
        for a in optimal_batches(t, g):
            best, points = install(a)
            gaps = tuple(y-x for x, y in zip(points, points[1:]))
            for row in set(permutations(gaps)):
                c = 1
                for _ in range(t):
                    run = high = 0
                    for step in row:
                        run = run+step if step <= c else 0
                        high = max(high, run)
                    c = 2*c+high
                if c == best:
                    good.add(row)
        assert spacing_counts(t, g) == (len(good), len({min(w, w[::-1]) for w in good}))
    assert spacing_counts(5, 7) == (24, 12)


def test_span():
    assert design(3, 3) == (34, (0, 1, 2, 6))
    assert design(5, 7) == (756, (0, 1, 2, 6, 20, 34, 96, 316))
    assert design(12, 12)[0] == 2_141_504

    def clipped(a):
        c, s = 1, 0
        for count in a:
            s = min(209, s+count*c)
            c = 2*c+s
        return c

    candidates = optimal_batches(4, 9) | {(9, 0, 0, 0)}
    for length in range(1, 4):
        for count in range(10):
            for a in optimal_batches(length, count):
                candidates.add(a+(9-count,)+(0,)*(3-length))
    bills = {a: clipped(a) for a in allocations(4, 9)}
    assert len(candidates) == 34 and len(bills) == 220
    assert max(map(clipped, candidates)) == 464
    assert max(bills.values()) == 465
    assert [a for a, v in bills.items() if v == 465] == [(3, 2, 3, 1)]


def load_tests(loader, tests, pattern):
    from unittest import FunctionTestCase
    for check in (test_allocations, test_actual_replies, test_ordered_spacings, test_span):
        tests.addTest(FunctionTestCase(check))
    return tests


if __name__ == "__main__":
    test_allocations()
    test_actual_replies()
    test_ordered_spacings()
    test_span()
    print("Comb batches agree for 1..9 presses and 0..10 gaps, plus six literal reply checks.")

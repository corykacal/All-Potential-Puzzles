"""Night Line rules whose two shortest solutions are as far apart as possible.

python -B lab/night_gap.py 7
python -B lab/night_gap.py 9 --share 4
python -B lab/night_gap.py 30 --summary

A rule is a list of groups. A set of rows may be centered together when it is a
single row or lies inside one group. See research/travel/night_gap.md.
"""
import argparse


def widest(n):
    """Largest frame width over all hereditary rules on n rows, unit prices."""
    if n < 1:
        raise ValueError("at least one row")
    return 0 if n < 5 else 2 if n < 7 else 1 << (n-3)


def groups(n, share=2):
    """A rule on n rows with exactly two shortest solutions, widest(n) clicks apart."""
    if n < 7 or not 2 <= share <= n-5:
        raise ValueError("need n >= 7 and 2 <= share <= n-5")
    found = [{1, n-2, n}, {2, n-3, n}, {n-4, n-2}]
    if share > 2:
        found.append({share, n-3})
    return [frozenset(g) for g in found]


def permits(family):
    """Permission test on sets of rows for a list of groups."""
    return lambda s: len(s) <= 1 or any(s <= g for g in family)


def length(n, share=2):
    """Clicks in each of the two solutions."""
    return 10*2**(n-3) - 12*2**share + 14


def back(word):
    """The same clicks undone."""
    return [-x for x in reversed(word)]


def transfer(m, left, right, pivot):
    """Shortest script without waiting, from parked set `left` to `right` with row m right."""
    if m == 0:
        return []
    if m in left:
        return [m] + back(transfer(m-1, right, left-{m}, pivot))
    return (transfer(m-1, left, pivot[m], pivot) + [m, m]
            + back(transfer(m-1, right, pivot[m], pivot)))


def scripts(n, share=2):
    """Both shortest solutions as signed rows, plus right and minus left."""
    groups(n, share)
    empty = frozenset()
    pivot = {m: empty for m in range(1, n)}
    pivot[n-3], pivot[n-2] = frozenset([share]), frozenset([n-4])
    return tuple(tuple(transfer(n, empty, empty, pivot | {n: frozenset(last)}))
                 for last in ((1, n-2), (2, n-3)))


def difference(a, b):
    """Smallest half-open interval of clicks containing every difference."""
    if len(a) != len(b) or a == b:
        raise ValueError("distinct scripts of equal length required")
    spots = [i for i, (x, y) in enumerate(zip(a, b)) if x != y]
    return spots[0], spots[-1]+1


def attains(n, allowed):
    """Does this hereditary rule reach the maximum? Decided without any search. Needs n >= 7."""
    def ok(*rows):
        return allowed(frozenset(rows))
    return (not any(ok(i, j) for j in range(3, n-3) for i in range(1, j-1))
            and ok(n-4, n-2) and ok(1, n-2, n) and ok(2, n-3, n)
            and not any(ok(t, n-2, n) for t in range(2, n-3))
            and not any(ok(t, n-3, n) for t in range(3, n-4)))


def replay(n, word):
    """All positions of a script started with every row left."""
    state = ["L"]*n
    yield "".join(state)
    for click in word:
        i = abs(click)-1
        state[i] = "LCR"["LCR".index(state[i]) + (1 if click > 0 else -1)]
        yield "".join(state)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("size", type=int)
    parser.add_argument("--share", type=int, default=2, help="partner of row n-3 in its own pair")
    parser.add_argument("--summary", action="store_true", help="omit the strips")
    args = parser.parse_args()
    n = args.size
    table = groups(n, args.share)
    print("Centers may share a group:", ", ".join(" ".join(map(str, sorted(g))) for g in table))
    print(f"{length(n, args.share)} clicks, two shortest solutions, {widest(n)} clicks apart")
    if args.summary:
        return
    if n > 12:
        parser.error("use --summary for more than twelve rows")
    a, b = scripts(n, args.share)
    i, j = difference(a, b)
    board = list(replay(n, a))
    print(f"They differ on clicks {i+1} to {j}, from {board[i]} to {board[j]}")
    for word in (a, b):
        print(*(f"{x:+d}" for x in word[i:j]))


if __name__ == "__main__":
    main()

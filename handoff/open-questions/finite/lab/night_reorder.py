"""Night Line rules whose shortest solutions need the widest rearrangement of tiles.

python -B lab/night_reorder.py 8
python -B lab/night_reorder.py 11
python -B lab/night_reorder.py 9 --low 5 --strips

A rule is a list of groups. A set of rows may be centered together when it is a
single row or lies inside one group. See research/travel/night_reorder.md.
"""
import argparse


def window(n, r):
    """Tiles that must be rearranged at once in the family, 5 <= r <= n-3."""
    return 3*2**(n-2) - 19*2**(n-r)//4 - 2**(r-1) + 6


def best(n):
    """The best place r for the tie and its window."""
    if n < 8:
        raise ValueError("at least eight rows")
    r = max(range(5, n-2), key=lambda r: window(n, r))
    return r, window(n, r)


def groups(n, r):
    """Groups of the family. Rows above r+3 may share the center with row r+2 only."""
    if not 5 <= r <= n-3:
        raise ValueError("need 5 <= r <= n-3")
    t = r+2
    return [frozenset(g) for g in ({2, r-1}, {r-2, r}, {1, r, t}, {2, r-1, t})] + [
        frozenset({t, m}) for m in range(t+2, n+1)]


def permits(family):
    """Permission test on sets of rows for a list of groups."""
    return lambda s: len(s) <= 1 or any(s <= g for g in family)


def length(n, r):
    """Clicks in every solution of the family."""
    t, below = r+2, 3*2**r - 22
    price = 2*(1 + below - (2**(r-1) - 4))
    return 2**(n-t)*(below+3) + price - 2*(2**(r-1) - 4) - 2


def back(word):
    """The same clicks undone."""
    return [-x for x in reversed(word)]


def script(n, r, choices):
    """The solution without waits that parks choices[0], choices[1] when row r+2 crosses."""
    groups(n, r)
    t, empty, queue = r+2, frozenset(), list(choices)
    first, last = queue
    pivot = {m: empty for m in range(1, n+1)}
    pivot[r-1], pivot[r] = frozenset([2]), frozenset([r-2])
    for m in range(t+2, n+1):
        pivot[m] = frozenset([t])

    def low(m, left, right):
        """Transfer below row t. All choices are forced."""
        if m == 0:
            return []
        if m in left:
            return [m] + back(low(m-1, right, left-{m}))
        return low(m-1, left, pivot[m]) + [m, m] + back(low(m-1, right, pivot[m]))

    def high(m, left, right, pick):
        """Transfer on m >= t rows. At most the first crossing of row t is open."""
        if m == t:
            if t in left:
                return [t] + back(low(t-1, right, left-{t}))
            return low(t-1, left, pick) + [t, t] + back(low(t-1, right, pick))
        return high(m-1, left, pivot[m], pick) + [m, m] + back(high(m-1, right, pivot[m], pick))

    top = pivot[n]
    return high(n-1, empty, top, first) + [n, n] + back(high(n-1, empty, top, last))


def pair(n, r):
    """Two solutions with the same tiles and the widest difference."""
    one, two = frozenset({1, r}), frozenset({2, r-1})
    return script(n, r, (one, two)), script(n, r, (two, one))


def difference(a, b):
    """Smallest half-open interval of clicks containing every difference."""
    spots = [i for i, (x, y) in enumerate(zip(a, b)) if x != y]
    return spots[0], spots[-1]+1


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("size", type=int)
    parser.add_argument("--low", type=int, help="row r of the tie, by default the best one")
    parser.add_argument("--strips", action="store_true", help="print both strips between the parts")
    args = parser.parse_args()
    n = args.size
    r = args.low or best(n)[0]
    print("Centers may share a group:", ", ".join(" ".join(map(str, sorted(g))) for g in groups(n, r)))
    print(f"{length(n, r)} clicks, {window(n, r)} of them must be rearranged at once")
    if n <= 16:
        a, b = pair(n, r)
        i, j = difference(a, b)
        print(f"The two solutions differ on clicks {i+1} to {j}")
        if args.strips:
            for word in (a, b):
                print(*(f"{x:+d}" for x in word[i:j]))


if __name__ == "__main__":
    main()

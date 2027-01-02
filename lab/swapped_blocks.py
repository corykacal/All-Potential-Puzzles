"""One pass tables for every finite group whose Sylow subgroups are all cyclic.

Such a group has generators a, b with a^m = b^n = 1, b a b^-1 = a^r and m prime to n(r-1).
Two controls X, Y act on two rows that they exchange. At length t = 2j the word
X^t Y^t (XY)^(-t) (rightmost factor first) acts on the first row as the element a^(2j) b^j.
"""
import sys
from math import gcd


def controls(m, r, n):
    """The two permutations, as lists of images of the slots 0, 1, 2, ..."""
    if gcd(m, n*(r-1)) != 1 or pow(r, n, m) != 1 % m:
        raise ValueError("need m prime to n(r-1) and r^n = 1 modulo m")
    c = pow(1-r, -1, m) if m > 1 else 0
    back = pow(r, -1, m) if m > 1 else 0
    # slots: two rows of points u + v*k with k*k = r modulo m, then two rows of n points
    small = next((k for k in range(m) if k*k % m == r % m and gcd(1-k, m) == 1), None)
    if small is None:
        points = [(u, v) for u in range(m) for v in range(m)]
        up = lambda p: ((p[0]+c) % m, (p[1]+c) % m)
        down = lambda p: (r*(p[1]-c) % m, (p[0]-c) % m)
        over = lambda p: ((p[1]-c) % m, (back*p[0]-c) % m)
    else:
        a, other = pow(1-small, -1, m) if m > 1 else 0, pow(small, -1, m) if m > 1 else 0
        points = list(range(m))
        up = lambda p: (p+a) % m
        down = lambda p: small*(p-a) % m
        over = lambda p: (other*p-a) % m
    slots = [("row", s, p) for s in (0, 1) for p in points]
    first = {("row", s, p): ("row", 1-s, up(p)) for s in (0, 1) for p in points}
    second = {("row", 1, p): ("row", 0, down(p)) for p in points}
    second.update({("row", 0, p): ("row", 1, over(p)) for p in points})
    if any(pow(r, j, m) == 1 % m for j in range(1, n)):
        slots += [("turn", s, p) for s in (0, 1) for p in range(n)]
        for p in range(n):
            first["turn", 0, p] = "turn", 1, (p+1) % n
            first["turn", 1, p] = "turn", 0, p
            second["turn", 0, p] = "turn", 1, p
            second["turn", 1, p] = "turn", 0, p
    place = {s: i for i, s in enumerate(slots)}
    return [place[first[s]] for s in slots], [place[second[s]] for s in slots]


def address(m, n, translation, turn):
    """The even length below 2mn that returns the map p -> r^turn p + translation."""
    half = translation * pow(2, -1, m) % m if m > 1 else 0
    return 2*next(j for j in range(m*n) if j % m == half and j % n == turn % n)


if __name__ == "__main__":
    m, r, n = map(int, sys.argv[1:4]) if len(sys.argv) > 3 else (7, 2, 3)
    x, y = controls(m, r, n)
    print("order", m*n, "slots", len(x))
    print("X", *x)
    print("Y", *y)

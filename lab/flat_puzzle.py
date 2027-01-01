"""Long Clasp. Construct, play and audit a bank of detented blocking bars.

python -B lab/flat_puzzle.py
python -B lab/flat_puzzle.py --half 6 --gap 2 --show
python -B lab/flat_puzzle.py --half 100 --gap 50 --formula
"""
import argparse
from typing import NamedTuple


class Key(NamedTuple):
    name: str
    toggle: int
    needs: tuple[int, ...]


class Play(NamedTuple):
    clicks: int
    presses: int
    keys: tuple[str, ...]
    levels: tuple[int, ...]


def bank(n, extra=0):
    """Split n catches into extra+1 blocks, dedicating a bar to each cut."""
    if n < 1 or not 0 <= extra < n:
        raise ValueError("need 1 <= catches and 0 <= extra < catches")
    small, longer = divmod(n, extra+1)
    width = n+extra
    keys = []

    def add(i, pair, slots, height):
        need = [0]*width
        for j in slots:
            need[j] = height
        keys.append(Key(("T" if pair else "S")+str(i+1),
                        (3 if pair else 1) << i, tuple(need)))

    start = 0
    for part in range(extra+1):
        size = small + int(part < longer)
        finish = start + size
        if size == 1:
            add(start, False, [start], 1)
        else:
            middle = start + size//2
            for half in (range(start, middle), range(finish-1, middle-1, -1)):
                for j, i in enumerate(half):
                    add(i, False, half[:j+1], len(half)-j+1)
                    if j:
                        add(min(i, half[j-1]), True, [i], len(half)-j+2)
            add(middle-1, True, range(start, finish), 1)
        if part < extra:
            add(finish-1, True, [n+part], 1)
        start = finish
    return tuple(sorted(keys, key=lambda k: (k.name[0], k.toggle)))


def stats(keys):
    return (len(keys[0].needs),
            sum(v > 0 for key in keys for v in key.needs),
            max(max(key.needs) for key in keys))


def audit(n, keys):
    """Every positive key needs a bar higher than all negative keys."""
    for a in range(n):
        for b in range(a+1, n+1):
            interval = (1 << b) - (1 << a)
            positive = [k for k in keys if (k.toggle & interval).bit_count() % 2]
            other = [k for k in keys if k not in positive]
            floor = [max((k.needs[i] for k in other), default=0) for i in range(len(keys[0].needs))]
            for k in positive:
                if not any(x > y for x, y in zip(k.needs, floor)):
                    return (interval, k.name)
    return None


def play(keys, ids):
    """Set each bar to the least level needed by the requested presses."""
    levels = [0]*len(keys[0].needs)
    state = 0
    for i in ids:
        key = keys[i]
        state ^= key.toggle
        levels = list(map(max, levels, key.needs))
    return state, Play(sum(levels), len(ids), tuple(keys[i].name for i in ids), tuple(levels))


def solve(n, target, extra=0):
    """Exact small-instance search. Each choice of twin keys fixes all singles."""
    if not 0 <= target < 1 << n:
        raise ValueError("target outside the bank")
    keys = bank(n, extra)
    best = None
    for twins in range(1 << (n-1)):
        singles = target ^ twins ^ (twins << 1)
        used = singles | (twins << n)
        ids = [i for i in range(2*n-1) if used >> i & 1]
        state, trial = play(keys, ids)
        assert state == target
        if best is None or trial < best:
            best = trial
    return best


def prices(half, gap):
    """At rank, return the two click bounds in the symmetric challenge."""
    if not 1 <= gap < half:
        raise ValueError("need 1 <= gap < half")
    k = half - gap
    return 2*k*(gap+2), 2*k + gap*(gap+5)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--half", type=int, default=3)
    p.add_argument("--gap", type=int, default=1)
    p.add_argument("--extra", type=int, default=0)
    p.add_argument("--formula", action="store_true")
    p.add_argument("--show", action="store_true")
    args = p.parse_args()
    h, q = args.half, args.gap
    n, left, right = 2*h, h-q, h+q+1
    if not 1 <= q < h or not 0 <= args.extra < n:
        p.error("need 1 <= gap < half and 0 <= extra < twice the half")
    if args.formula and (args.extra or args.show):
        p.error("the formula uses the minimum bar count and skips the key table")
    print(f"Clear catches {left} and {right} of {n}")
    if not args.extra:
        solo, chain = prices(h, q)
        print(f"Two singles cost {solo} clicks, the chain costs {chain}")
        if args.formula:
            if solo <= chain:
                print(f"Minimum clicks {solo}, press S{left} and S{right}")
            else:
                print(f"Minimum clicks {chain}, {2*q+1} presses from T{left} through T{right-1}")
            return
    if n > 18:
        p.error("use --formula for larger symmetric challenges")
    keys = bank(n, args.extra)
    if args.show:
        for key in keys:
            print(key.name, *key.needs)
    print("Bars, contacts, maximum height", *stats(keys))
    print("Interval audit", audit(n, keys) or "passed")
    print(solve(n, (1 << (left-1)) | (1 << (right-1)), args.extra))


if __name__ == "__main__":
    main()

"""Half Turn. Arrange a two-faced row and restore selected windows after a feed."""

import argparse


def _triple(runs):
    if len(runs) != 3 or any(type(k) is not int or k < 1 for k in runs):
        raise ValueError("supply three positive run lengths")
    return sorted(runs)


def row(runs):
    """Use the given cyclic order. Each printed bit is one tile, 0 or 1 face up."""
    _triple(runs)
    a, b, c = runs
    return "0" * a + "1" * b + "0" * c


def prices(runs):
    """Worst additional feeds for one, two and three windows, or None on failure."""
    a, b, c = _triple(runs)
    n = a+b+c
    width = min(2*(a+b), c - (a if a == b or b == c else 0))
    return None if width == 0 else (c, 2*n-width, 2*n-1)


def designs(n):
    """Yield every optimal triple up to rotation and reflection, n >= 8."""
    if type(n) is not int or n < 8:
        raise ValueError("automatic designs require at least eight tiles")
    width = 2*n // 3
    for m in range((width+1)//2, n-width+1):
        for a in range(1, (m+1)//2):
            yield a, m-a, n-m


def _feed(state):
    return state[1:] + ("1" if state[0] == "0" else "0")


def trap(runs, count):
    """Find a worst phase and one-based windows in a single scan of the stream."""
    a, b, c = _triple(runs)
    bill = prices(runs)
    if bill is None:
        raise ValueError("equal runs fail the coverage rule")
    if count == 1:
        windows, target = (1,), "0"
    elif count == 2:
        distance = c if bill[1] == 2*c else b
        windows, target = (1, distance+1), "00"
    elif count == 3:
        windows, target = (1, 2, a+2), "101" if a < b else "100"
    else:
        raise ValueError("choose one, two or three windows")
    s = row(runs)
    stream = s + s.translate(str.maketrans("01", "10"))
    period = len(stream)
    hits = [i for i in range(period)
            if all(stream[(i+w-1) % period] == t for w, t in zip(windows, target))]
    pairs = zip(hits, hits[1:] + [hits[0]+period])
    phase = next(i for i, j in pairs if j-i-1 == bill[count-1])
    return phase, windows


def photo(runs, phase, windows):
    """Return before, after the imposed feed, restored row and extra feed count.

    Windows use the one-based positions printed in the challenge.
    """
    initial = row(runs)
    n = len(initial)
    if not windows or len(set(windows)) != len(windows) or any(
            type(w) is not int or not 1 <= w <= n for w in windows):
        raise ValueError("choose distinct positions from 1 through n")
    sequence = initial
    for _ in range(phase % (2*n)):
        sequence = _feed(sequence)
    after = current = _feed(sequence)
    for cost in range(2*n):
        if all(sequence[w-1] == current[w-1] for w in windows):
            return sequence, after, current, cost
        current = _feed(current)
    raise AssertionError("a full lap and its complement must restore the row")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--size", type=int, help="find all optimal layouts")
    choice.add_argument("--runs", nargs=3, type=int, metavar=("A", "B", "C"))
    parser.add_argument("--trap", type=int, choices=(1, 2, 3),
                        help="select the hardest phase and windows automatically")
    parser.add_argument("--phase", type=int, default=11)
    parser.add_argument("--windows", nargs="+", type=int, default=(1, 4))
    args = parser.parse_args()
    try:
        if args.size is not None:
            for runs in designs(args.size):
                print(*runs, "   costs", *prices(runs))
            return
        runs = args.runs or (1, 3, 8)
        bill = prices(runs)
        if args.trap:
            args.phase, args.windows = trap(runs, args.trap)
            print("Phase", args.phase, "  windows", *args.windows)
        old, now, recovered, cost = photo(runs, args.phase, args.windows)
    except ValueError as exc:
        parser.error(str(exc))
    if bill is None:
        print("Fails pair coverage. Equal runs repeat too soon.")
    else:
        print("Worst extra feeds for one, two and three windows", *bill)
    print("Photo   ", old)
    print("Start   ", now)
    print("Restored", recovered, "after", cost, "extra feeds")


if __name__ == "__main__":
    main()

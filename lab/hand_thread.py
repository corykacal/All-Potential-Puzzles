"""Cheapest peg turns for Hub and Rim. See research/puzzles/hand_thread.md.

Signed one-based letters. Hub 1, rim pegs 2, 3, ... in rim order.
"""

import argparse


def rims(sizes):
    out, first = [], 2
    for n in sizes:
        if type(n) is not int or n < 5:
            raise ValueError("each rim needs at least five pegs")
        out.append(tuple(range(first, first + n)))
        first += n
    if not out:
        raise ValueError("need at least one rim")
    return out


def edges(sizes):
    return {(1, x) for r in rims(sizes) for x in r} | {
        tuple(sorted(pair)) for r in rims(sizes) for pair in zip(r, r[1:] + r[:1])
    }


def project(word, keep):
    """Remove all other pegs and freely reduce in the order wound."""
    stack = []
    for x in word:
        if abs(x) in keep:
            if stack and stack[-1] == -x:
                stack.pop()
            else:
                stack.append(x)
    return tuple(stack)


def audit(sizes, word):
    """First counterexample, or None after checking every survivor set."""
    n = 1 + sum(sizes)
    if n > 18:
        raise ValueError("all-subset check limited to 18 pegs")
    goals = edges(sizes)
    if any(not 1 <= abs(x) <= n for x in word):
        raise ValueError("unknown peg")
    for mask in range(1 << n):
        keep = {i + 1 for i in range(n) if mask >> i & 1}
        if bool(project(word, keep)) != any(a in keep and b in keep for a, b in goals):
            return tuple(sorted(keep))
    return None


def _extra(r):
    return (len(r) + 1) // 2 - 2


def _choices(groups, price):
    # Keep the cheapest unrounded sum for each parity of extra hub turns.
    previous = {0: 0}
    steps = []
    for r in groups:
        best = {}
        for parity, cost in previous.items():
            for thick, amount in ((False, _extra(r)), (True, 0)):
                change = 2 * min(price[x] for x in r) if thick else price[1] * amount
                q = (parity + amount) % 2
                proposal = (cost + change, thick, parity)
                if q not in best or proposal < best[q]:
                    best[q] = proposal
        steps.append(best)
        previous = {q: opt[0] for q, opt in best.items()}
    total, q = min((cost + parity * price[1], parity) for parity, cost in previous.items())
    heavy = []
    for step in reversed(steps):
        _, repeat, q = step[q]
        heavy.append(repeat)
    return total, heavy[::-1]


def _thin_parts(r, weights):
    """Return pieces to place before and after the next nested rim."""
    n = len(r)
    # The selected gaps are after the positive letters of these blocks.
    selected = list(range(1, n, 2))
    if n % 2:
        selected.append(n - 1)
        # The last two gaps cover a common chord. Give them equal signs.
        j = next(i for i in range(len(weights) - 1) if weights[i] * weights[i + 1] > 0)
        shift = (len(selected) - 2 - j) % len(selected)
        selected = selected[shift:] + selected[:shift]
    circle = [v for i, x in enumerate(r) for v in (x, -r[i - 1])]
    cut = 2 * selected[0] + 1
    circle = circle[cut:] + circle[:cut]
    cuts = [(2 * i + 1 - cut) % len(circle) for i in selected]
    left = []
    for a, b, w in zip(cuts, cuts[1:], weights):
        if a:
            left.append(w)
        left.extend(circle[a:b])
    return left, circle[cuts[-1]:]


def _thin_chain(groups):
    if not groups:
        return [1, -1]
    extra = sum(map(_extra, groups))
    half = 1 + (extra + 1) // 2
    signs = [1] * half + [-1] * half
    offset = 1 + extra % 2
    word, ends = signs[:offset], []
    prefix = offset
    for r in groups:
        middle = signs[offset:offset + _extra(r)]
        weights = [prefix] + middle + [-prefix - sum(middle)]
        start, end = _thin_parts(r, weights)
        word.extend(start)
        ends.append(end)
        offset += len(middle)
        prefix = -weights[-1]
    word.append(-1)
    for end in reversed(ends):
        word.extend(end)
    return word


def _thick_parts(r, price):
    """Insert around one positive hub turn. Repeat a cheapest rim peg."""
    i = min(range(len(r)), key=lambda j: price[r[j]])
    v = r[i]
    path = list(r[i + 1:] + r[:i])
    a, b = path[:], path[:]
    for start, order in ((1, a), (0, b)):
        for j in range(start, len(order) - 1, 2):
            order[j], order[j + 1] = order[j + 1], order[j]
    a.insert(1, v)
    b.insert(0, v)
    k = a.index(path[-1])
    a[k:k + 1] = [v, path[-1], -v]
    return a, [-x for x in reversed(b)]


def solve(sizes, prices=None):
    """Return an optimum cost and a witness. Prices start at the hub."""
    groups = rims(sizes)
    n = 1 + sum(map(len, groups))
    price = [0] + ([1] * n if prices is None else list(prices))
    if len(price) != n + 1 or any(type(c) is not int or c < 0 for c in price):
        raise ValueError("supply one nonnegative integer price per peg")
    extra, thick = _choices(groups, price)
    word = _thin_chain([r for r, repeat in zip(groups, thick) if not repeat])
    wrappers = [_thick_parts(r, price) for r, repeat in zip(groups, thick) if repeat]
    start = [x for a, _ in wrappers for x in a]
    end = [x for _, b in reversed(wrappers) for x in b]
    result = tuple(start + [word[0]] + end + word[1:])
    return 2 * sum(price) + extra, result


def readers(sizes, minimize="cords", budget=None):
    """Two forward scans of a list of distinct pegs, one cord per star.

    Return first-scan commands. Second-scan commands are their inverses.
    Each cord uses its own local pegs 1, 2, 3. Missing commands do nothing.
    Supplying a cord budget overrides the default and minimizes turns.
    """
    if minimize not in ("cords", "turns"):
        raise ValueError("minimize cords or turns")
    groups = rims(sizes)
    minimum = sum((len(r) + 1) // 2 for r in groups)
    if budget is None:
        budget = minimum if minimize == "cords" else sum(map(len, groups))
    if type(budget) is not int or budget < minimum:
        raise ValueError(f"need at least {minimum} cords")
    spare = budget - minimum
    result = []
    for r in groups:
        n = len(r)
        used = min(spare, n // 2 - (n + 2) // 3)
        k = n // 2 - used
        spare -= used
        # Center-to-center gaps of 2 and 3. A gap of 3 leaves a single edge.
        i = 0
        for j in range(k):
            result.append({1: (1,), r[i]: (2,), r[i - 1]: (3,), r[(i + 1) % n]: (3, 3)})
            if j < n - 2 * k:
                result.append({r[(i + 1) % n]: (1,), r[(i + 2) % n]: (2,)})
                i += 3
            else:
                i += 2
    return result


def scan(commands, survivors):
    """Raw two-pass thread for one reader. Repeats violate the promise."""
    first = tuple(x for v in survivors for x in commands.get(v, ()))
    return first + tuple(-x for x in first)


def display(word):
    names = " habcdefgijklmnopqrstuvwxyz"
    if any(abs(x) >= len(names) for x in word):
        return " ".join(map(str, word))
    return "".join(names[x] if x > 0 else names[-x].upper() for x in word)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs="*", default=[5])
    parser.add_argument("--prices", type=int, nargs="+")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        cost, word = solve(args.sizes, args.prices)
        print("Minimum price", cost)
        print("Turns", len(word), display(word))
        if args.check:
            bad = audit(args.sizes, word)
            if bad is not None:
                raise SystemExit(f"Failed survivor set {bad}")
            print("Survivor sets checked", 2 ** (sum(args.sizes) + 1))
    except ValueError as exc:
        parser.error(str(exc))

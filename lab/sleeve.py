"""Two Laps. Exact seating and sleeve tests for a cyclic slotted linkage.

python -B lab/sleeve.py
python -B lab/sleeve.py --swing 0 --band 5/16
python -B lab/sleeve.py --show LRLRRH
python -B lab/sleeve.py --copies 7
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from typing import NamedTuple


# Twice the output is sign * input + intercept + (2 - sign) * sleeve.
CARDS = {"L": (1, 0), "H": (1, 1), "R": (-1, 2)}
KIT = "LLHRRR"


def check(word):
    if not word or set(word) - CARDS.keys():
        raise ValueError("expected a nonempty clockwise word over LHR")


class Post(NamedTuple):
    height: Q
    gain: Q


def profile(word):
    """Home heights and maximum displacement per unit of independent stroke."""
    check(word)
    sign_product = scale = 1
    centre = spread = 0
    for card in word:
        sign, offset = CARDS[card]
        centre = sign * centre + offset * scale
        spread += (2 - sign) * scale
        scale *= 2
        sign_product *= sign
    # The denominator includes the sign, even for the absolute gains.
    denominator = scale - sign_product
    posts = []
    for card in word:
        posts.append(Post(Q(centre, denominator), Q(spread, denominator)))
        sign, offset = CARDS[card]
        centre = (sign * centre + offset * denominator) // 2
        spread = (spread + (2 - sign) * (scale - 1)) // 2
    return posts


def limit(posts):
    """Largest independent half-stroke with full height range [0, 1]."""
    return min(min(x, 1-x) / g for x, g in posts)


def radius(posts, swing):
    """Required half-width of a band centred at half height."""
    if swing < 0:
        raise ValueError("negative stroke")
    return max(abs(x - Q(1, 2)) + g * swing for x, g in posts)


def pose(word, offsets):
    """One exact closed setting, ignoring stops to expose any obstruction."""
    check(word)
    y = Q()
    sign_product = 1
    intercepts = []
    for card, shift in zip(word, offsets, strict=True):
        sign, bias = CARDS[card]
        b = bias + (2 - sign) * Q(shift)
        intercepts.append((sign, b))
        y = (sign * y + b) / 2
        sign_product *= sign
    x = y / (1 - Q(sign_product, 2**len(word)))
    heights = []
    for sign, b in intercepts:
        heights.append(x)
        x = (sign * x + b) / 2
    return heights


def sweep(word):
    """Endpoint signs that expose every individual post maximum and minimum."""
    check(word)
    signs = [1] * len(word)
    suffix = 1
    for i in reversed(range(len(word))):
        signs[i] = suffix
        suffix *= CARDS[word[i]][0]
    if suffix == 1:
        yield tuple(signs)
        yield tuple(-v for v in signs)
    else:
        for _ in range(2):
            for i in range(len(word)):
                yield tuple(signs)
                signs[i] *= -1


def orders(stock):
    """One representative per clockwise multiset order, with L before H before R."""
    check(stock)
    counts = Counter(stock)
    alphabet = tuple(c for c in CARDS if counts[c])
    path = []

    def visit():
        if len(path) == len(stock):
            if all(path <= path[i:] + path[:i] for i in range(1, len(path))):
                yield "".join(alphabet[j] for j in path)
            return
        for code, card in enumerate(alphabet):
            if counts[card] and (path or code == 0):
                counts[card] -= 1
                path.append(code)
                yield from visit()
                path.pop()
                counts[card] += 1
    yield from visit()


def best(copies):
    """Sharp maximum for an inventory of k copies of LLHRRR."""
    if copies < 1:
        raise ValueError("expected a positive number of kits")
    scale = 64**copies
    return Q(189, 1625) * Q(scale - (-1)**copies, scale - 1)


def forbidden(block, effective):
    """Certify impossibility from a lower bound on the incoming excursion."""
    check(block)
    r = Q(effective)
    if r < 0:
        raise ValueError("negative effective stroke")
    low, high = r, 1-r
    for card in block:
        sign, bias = CARDS[card]
        if sign < 0:
            low, high = high, low
        r = (r + (2-sign)*effective) / 2
        low = max(r, (sign*low + bias) / 2)
        high = min(1-r, (sign*high + bias) / 2)
        if low > high:
            return True
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--stock", default=KIT, help="small multiset to enumerate")
    mode.add_argument("--show", help="inspect one clockwise order")
    mode.add_argument("--copies", type=int, help="use the full-band theorem")
    parser.add_argument("--swing", type=Q, default=Q(1, 10))
    parser.add_argument("--band", type=Q, default=Q(1, 2), help="half-width")
    args = parser.parse_args()
    if args.swing < 0 or not 0 <= args.band <= Q(1, 2):
        parser.error("use nonnegative swing and band in [0, 1/2]")
    if args.copies is not None:
        if args.copies < 1 or args.band != Q(1, 2):
            parser.error("--copies needs a positive count and the full band")
        cap = best(args.copies)
        print(f"Best order ({KIT})^{args.copies}, maximum swing {cap}")
        print("Fits" if args.swing <= cap else "No order fits")
        return
    word = args.show if args.show is not None else args.stock
    if not word or set(word) - CARDS.keys():
        parser.error("use a nonempty clockwise word over LHR")
    if args.show is None:
        wins = 0
        for total, order in enumerate(orders(word), 1):
            need = radius(profile(order), args.swing)
            if need <= args.band:
                print(f"{order} fits with band {need}")
                wins += 1
        print(f"{wins} of {total} clockwise orders fit")
        return
    posts = profile(word)
    print("Home", *(str(x) for x, _ in posts))
    print("Full-band swing limit", limit(posts))
    for setting in sweep(word):
        heights = pose(word, [a * args.swing for a in setting])
        prefix = "".join("+" if a == 1 else "-" for a in setting)
        for i, x in enumerate(heights):
            if abs(x - Q(1, 2)) > args.band:
                print(f"{prefix} would force post {i} to {x} outside the band")
                return
        print(prefix, "fits")


if __name__ == "__main__":
    main()

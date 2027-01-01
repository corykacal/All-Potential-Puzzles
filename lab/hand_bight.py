"""One Bight. Optimal elementary untangling of Vernitski's four-strand family."""
import argparse
from collections import Counter


def layout(p, q, under=False, printed=False):
    if type(p) is not int or type(q) is not int or min(abs(p), abs(q)) < 2:
        raise ValueError("require integer |p|, |q| >= 2")
    x, z = ("C", "A") if printed else ("a", "c")
    return (x.swapcase(), z.swapcase()) if under else (x, z)


def start(p=2, q=2, under=False, printed=False):
    x, z = layout(p, q, under, printed)

    def outer(t):
        middle = ("b" if t > 0 else "B") * abs(t)
        return x + z.swapcase() + middle + z + x.swapcase()

    middle = ("b" if p > 0 else "B") * abs(p)
    return middle.swapcase() + outer(q) + middle + outer(-q)


def optimal_counts(p=2, q=2):
    layout(p, q)
    a, b = abs(p), abs(q)
    return {"add": 1, "pull": a+b+5, "slide": 2*(a+b), "swap": a*b}


def solve(p=2, q=2, under=False, printed=False):
    """Yield (operation, one-based position, first crossing of inserted bight or '')."""
    _, z = layout(p, q, under, printed)
    a, b = abs(p), abs(q)
    # Rewrite the first lifted twist once, leaving its inverse untouched.
    yield "add", a+4, z
    yield "slide", a+2, ""
    for j in range(1, b):
        yield "slide", a+3+j, ""
    yield "pull", a+b+4, ""
    # Peel one inner crossing at a time.
    for i in range(a, 0, -1):
        yield "slide", i+b+3, ""
        for j in range(b, 0, -1):
            yield "swap", i+j+2, ""
        yield "slide", i+1, ""
        yield "pull", i, ""
    # The untouched inverse supplies the return sweep.
    yield "pull", b+4, ""
    for j in range(b, 0, -1):
        yield "slide", j+2, ""
    yield "pull", 2, ""
    for j in range(b+2, 0, -1):
        yield "pull", j, ""


def move(word, op, position, letter=""):
    """Execute a local rule, rejecting alternating triangles."""
    i = position - 1
    if i < 0 or i > len(word) or set(word) - set("abcABC"):
        raise ValueError("invalid position or word")
    if op == "add" and len(letter) == 1 and letter in "abcABC":
        return word[:i] + letter + letter.swapcase() + word[i:]
    if not letter and i+1 < len(word):
        a, b = word[i:i+2]
        if op == "pull" and a == b.swapcase():
            return word[:i] + word[i+2:]
        if op == "swap" and {a.lower(), b.lower()} == {"a", "c"}:
            return word[:i] + b + a + word[i+2:]
        if op == "slide" and i+2 < len(word):
            c = word[i+2]
            if (a.lower() == c.lower() and abs(ord(a.lower())-ord(b.lower())) == 1
                    and (a != c or a.islower() == b.islower())):
                def signed(lane, sign):
                    return lane.lower() if sign.islower() else lane.upper()
                replacement = signed(b, c) + signed(a, b) + signed(b, a)
                return word[:i] + replacement + word[i+3:]
    raise ValueError(f"illegal {op} at position {position} in {word!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", nargs="?", type=int, default=2)
    parser.add_argument("q", nargs="?", type=int, default=2)
    parser.add_argument("--under", action="store_true", help="reverse the outer lift")
    parser.add_argument("--printed", action="store_true", help="use the block order in W_k")
    args = parser.parse_args()
    try:
        word = start(**vars(args))
    except ValueError as exc:
        parser.error(str(exc))
    peak = len(word)
    counts = Counter()
    print("Start       ", word)
    for op, position, letter in solve(**vars(args)):
        word = move(word, op, position, letter)
        counts[op] += 1
        peak = max(peak, len(word))
        print(f"{op:5} {position:3} {letter:1}  {word or '(clear)'}")
    if word or counts != optimal_counts(args.p, args.q):
        raise AssertionError("unexpected script result")
    print(f"{counts.total()} moves, peak {peak} crossings")


if __name__ == "__main__":
    main()

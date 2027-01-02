"""Certificates for minimally many adjustable readings. See research/spaces/detent_width.md."""
from itertools import combinations
from math import comb, prod
from random import Random

# (n, positions): span, score cap, rank scores from 1 through n, seed,
# list of rank profiles (one hexadecimal digit per rank) with decimal counts.
CASES = {
    (6, 5): (17, 1, "010011", 0, "123:2 234:7 1234:4 345:4 36:1 235:2"),
    (7, 5): (31, 1, "0010001", 1, "134:6 1234:1 2345:20 346:6 3456:1 347:1"),
    (8, 5): (31, 2, "00101112", 1, "14:5 47:5 2345:28 48:1 147:3 3456:28"),
    (9, 6): (49, 1, "000100001", 13, "1245:1 457:18 12345:8 3456:44 4567:13 458:9 23456:27 3457:5 459:1"),
    (10, 6): (47, 3, "0111011233", 29, "1456:10 3456:62 2456:14 5a:1 4567:62 458:4 23456:31 3457:27 5678:31 589:10"),
    (11, 6): (71, 2, "01010011222", 21, "4567:74 13456:11 23456:9 5678:65 4568:45 56a:11 34567:145 24567:46 5689:55 56b:1"),
    (12, 6): (79, 3, "000110111213", 434, "5678:117 6c:1 4678:53 68a:54 34567:207 6ab:12 23567:13 24567:41 5679:155 5689:65 12678:12 45678:194"),
    (13, 6): (111, 3, "1111100112333", 10, "67a:86 34567:252 3678:34 67b:77 45678:446 67c:13 14678:13 25678:74 56789:515 67d:1 24678:4 6789a:200 678b:1"),
    (13, 7): (97, 1, "0000010000001", 243, "67b:78 45678:583 678a:30 679a:256 67c:13 124567:10 134567:3 234567:68 34678:51 35678:164 56789:459 67d:1"),
    (14, 6): (111, 3, "00010101111213", 0, "6789:200 23467:17 45678:937 14678:14 23478:32 25678:41 35678:315 56789:709 79ab:305 79c:91 67d:14 2479:1 6789a:696 678b:59 67e:1"),
    (15, 7): (159, 3, "000111001112333", 1, "56789:860 78d:5 6789a:931 678b:176 78e:15 36789:455 789ab:1189 78f:1 178c:15 678c:440 2789a:105 5678a:778 456789:1365 789d:100"),
}


def lower_margin(n, positions):
    """Verify an obstruction for span Q-1 even with fractional profile counts."""
    q, cap, digits, _, _ = CASES[n, positions]
    if len(digits) != n:
        raise ValueError("One score per rank required")
    scores = (0,) + tuple(map(int, digits))
    width = comb(n, n//2)
    mandatory = {n//2, (n+1)//2}
    optional = sorted(set(range(1, n+1)) - mandatory)
    # Only this row needs a position restriction to rule out the cheaper span.
    depth = positions-1 if (n, positions) == (13, 6) else n
    for count in range(depth-len(mandatory)+1):
        for extra in combinations(optional, count):
            ranks = sorted(mandatory.union(extra))
            if prod(1+b-a for a, b in zip([0]+ranks, ranks)) <= q:
                if sum(scores[r] for r in ranks) > cap:
                    raise ValueError(f"Profile {ranks} beats claimed score cap")
    margin = sum(comb(n, i)*s for i, s in enumerate(scores))-cap*width
    if margin <= 0:
        raise ValueError("Insufficient total score")
    return margin


def _masks(top, rank):
    bits = [1 << i for i in range(top.bit_length()) if top >> i & 1]
    return (sum(c) for c in combinations(bits, rank))


def _matching(cols, rng):
    """Maximum matching via augmenting paths. The seed only breaks ties."""
    left, right = {}, {}
    order = list(cols)
    rng.shuffle(order)
    order.sort(key=lambda i: len(cols[i]))
    for i in order:
        rng.shuffle(cols[i])
    for root in order:
        queue = [root]
        via = {}
        end = None
        for i in queue:
            for y in cols[i]:
                if y in via:
                    continue
                via[y] = i
                if y not in right:
                    end = y
                    break
                queue.append(right[y])
            if end is not None:
                break
        while end is not None:
            i = via[end]
            right[end] = i
            end, left[i] = left.get(i), end
    return left


def profiles(n, positions):
    """Expand the compact certificate in matching order."""
    for token in CASES[n, positions][-1].split():
        digits, count = token.split(":")
        ranks = tuple(int(x, 16) for x in digits)
        for _ in range(int(count)):
            yield ranks


def witness(n, positions):
    """Lift the given profile counts to a partition of actual nonempty masks."""
    rng = Random(CASES[n, positions][3])
    ranks = list(profiles(n, positions))
    middle, full = n//2, (1 << n)-1
    bases = list(_masks(full, middle))
    rng.shuffle(bases)
    rows = [[x] for x in bases]
    for step in (-1, 1):
        for r in range(middle+step, 0 if step < 0 else n+1, step):
            # For supersets take submasks of the complement, then complement back.
            z, col, size = (0, 0, r) if step < 0 else (full, -1, n-r)
            cols = {i: [z ^ x for x in _masks(z ^ rows[i][col], size)]
                    for i, p in enumerate(ranks) if r in p}
            match = _matching(cols, rng)
            if len(match) != len(cols):
                raise ValueError(f"Unmatched rows at rank {r}")
            for i, x in match.items():
                if step < 0:
                    rows[i].insert(0, x)
                else:
                    rows[i].append(x)
    return tuple(map(tuple, rows))


def jumps(n):
    """Pairs of ranks whose consecutive blocks overlap after a width shift."""
    if n < 1:
        raise ValueError("Positive n required")
    width = comb(n, n//2)
    blocks = []
    total = 0
    for r in range(1, n+1):
        blocks.append((total, total+comb(n, r)))
        total = blocks[-1][1]
    for j, (low, high) in enumerate(blocks, 1):
        for i, (start, stop) in enumerate(blocks[:j-1], 1):
            if max(start+width, low) < min(stop+width, high):
                yield i, j


def jump_bound(n):
    """Sufficient positions and span by maximum length and product on rank paths."""
    lengths = [1]*(n+1)
    products = list(range(1, n+2))
    for i, j in jumps(n):
        lengths[j] = max(lengths[j], lengths[i]+1)
        products[j] = max(products[j], products[i]*(1+j-i))
    return 1+max(lengths), max(products)-1


def blocks(n, count):
    """Return inclusive rank intervals for a budget strictly above width."""
    width, total = comb(n, n//2), (1 << n)-1
    if not width < count <= total:
        raise ValueError("Need width < readings <= number of trials")
    length = min(n, (total-width+count-width-1)//(count-width))
    sizes = [comb(n, r) for r in range(n+1)]
    for first in range(1, length+1):
        cuts = [0, *range(first, n, length), n]
        parts = [(a+1, b) for a, b in zip(cuts, cuts[1:])]
        if sum(max(sizes[a:b+1]) for a, b in parts) <= count:
            return parts
    raise ValueError("No affordable offset")


def _partition(n, pairs, count):
    targets = [[] for _ in range(n+1)]
    for i, j in pairs:
        targets[i].append(j)
    full = (1 << n)-1
    edges = {x: [full ^ z for j in targets[x.bit_count()]
                 for z in _masks(full ^ x, n-j)] for x in range(1, full+1)}
    succ = _matching(edges, Random(0))
    while len(succ) > full-count:
        succ.popitem()  # Split chains to hit the requested budget exactly.
    starts = sorted(set(edges)-set(succ.values()))
    if len(starts) != count:
        raise ValueError("Too many chains")
    chains = []
    for x in starts:
        chain = [x]
        while x in succ:
            x = succ[x]
            chain.append(x)
        chains.append(tuple(chain))
    return tuple(chains)


def jump_partition(n):
    """Construct a width partition from the jump graph. Exponential, use small n."""
    return _partition(n, jumps(n), comb(n, n//2))


def block_partition(n, count):
    """Trade extra readings for short saturated chains. Exponential, use small n."""
    pairs = [(i, i+1) for a, b in blocks(n, count) for i in range(a, b)]
    return _partition(n, pairs, count)


if __name__ == "__main__":
    print("n positions span width lower_margin")
    for (n, k), (q, *_) in CASES.items():
        print(n, k, q, len(witness(n, k)), lower_margin(n, k))

"""Every removal order of few parts, in a filled cube.

An antimatroid on k parts is a family of sets, closed under union, in which
every nonempty set loses some part and stays in the family. These are exactly
the possible families of sets of parts that are off when parts leave one at a
time. This program lists them up to renaming and asks make_interlock.py for a
filled cube with one more part, the core, for each of them.

    python -B lab/apart/all_orders.py 3 4        3 parts and a core, 4 by 4 by 4
    python -B lab/apart/all_orders.py 4 5
"""
import itertools
import sys
import time

from make_interlock import check, search, shape
from solve import write_layers


def antimatroids(k):
    """One family of each kind, as sorted lists of bit masks."""
    full, middle, out, seen = (1 << k) - 1, range(1, (1 << k) - 1), [], set()
    renames = [[sum(1 << r[p] for p in range(k) if m >> p & 1) for m in range(full + 1)]
               for r in itertools.permutations(range(k))]
    for pick in range(1 << len(middle)):
        family = {0, full} | {m for i, m in enumerate(middle) if pick >> i & 1}
        if any(m and not any(m >> p & 1 and m ^ 1 << p in family for p in range(k)) for m in family):
            continue
        if any(a | b not in family for a in family for b in family):
            continue
        kind = min(tuple(sorted(r[m] for m in family)) for r in renames)
        if kind not in seen:
            seen.add(kind)
            out.append(list(kind))
    return sorted(out, key=lambda f: (len(f), f))


def words(family, k):
    """The family as rules for make_interlock.py: for each part the least sets that must be gone."""
    rules = []
    for p in range(k):
        need = [m for m in family if not m >> p & 1 and m | 1 << p in family]
        least = [m for m in need if not any(o != m and o & ~m == 0 for o in need)]
        names = ["".join(chr(65+q) for q in range(k) if m >> q & 1) for m in least]
        rules.append(chr(65+p) + ("" if names == [""] else "<" + "|".join(names)))
    return ";".join(rules)


def orders(family, k):
    count = {0: 1}
    for m in sorted(family, key=lambda m: bin(m).count("1"))[1:]:
        count[m] = sum(count[m ^ 1 << p] for p in range(k) if m >> p & 1 and m ^ 1 << p in count)
    return count[(1 << k) - 1]


def main(k, side, seconds=60):
    kinds, done = antimatroids(k), 0
    print(len(kinds), "kinds of removal order for", k, "parts and a core in a filled cube of side", side)
    for family in kinds:
        t = time.time()
        for parts, hollow, head in search(shape(f"cube:{side},{side},{side}"), k+1, family, seconds=seconds, small=3):
            assert not hollow and check(parts, family)
            done += 1
            print(f"\n{words(family, k)}   orders {orders(family, k)}   seconds {time.time() - t:.1f}")
            print("  ".join(write_layers(parts).replace("\n\n", "  ").split("\n")).replace("  ", " "), flush=True)
            break
        else:
            print("\nnot found", words(family, k), flush=True)
    print("\nfound", done, "of", len(kinds))


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]) if len(sys.argv) > 3 else 60)

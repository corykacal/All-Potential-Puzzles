"""Rings of bitten moons: no ring needs more than 4n - 2k - 1 turns.

A moon is a set of places. A place is a set of bits: 1 = shows its left neighbour a bite,
2 = shows its right neighbour a bite, 4 = shows the lid a bite. Of two neighbours at least
one shows the other a bite. A moon turns, to any of its places, only while both neighbours
show it a bite. The goal is that every moon shows the lid a bite. k counts the moons with
a place that shows both neighbours a bite. Written from the rule in
lab/engine/moonlock/README.md and not from the engine.
"""
import random
from itertools import product


def depth(moons):
    """Largest number of turns from any position that can reach the goal."""
    n = len(moons)
    legal = lambda s: all(s[i] & 2 or s[(i + 1) % n] & 1 for i in range(n))
    layer = [s for s in product(*([p for p in m if p & 4] for m in moons)) if legal(s)]
    seen, d = set(layer), -1
    while layer:
        d, after = d + 1, []
        for s in layer:
            for i in range(n):
                if s[i - 1] & 2 and s[(i + 1) % n] & 1:
                    for p in moons[i]:
                        t = s[:i] + (p,) + s[i + 1:]
                        if t not in seen:
                            seen.add(t)
                            after.append(t)
        layer = after
    return d


def bound(n, k):
    return 0 if k == 0 else 2 * n - 2 if k == 1 else 4 * n - 2 * k - 1


def main():
    rng = random.Random(1)
    for n, count in ((3, 20000), (4, 6000), (5, 800)):
        worst = {}
        for _ in range(count):
            moons = []
            for _ in range(n):
                pool = range(8) if rng.random() < .5 else [p for p in range(8) if p & 3 != 3]
                moons.append([p for p in pool if rng.random() < .6] or [4])
            k = sum(any(p & 3 == 3 for p in m) for m in moons)
            d = depth(moons)
            assert d <= bound(n, k), (moons, d)
            worst[k] = max(worst.get(k, 0), d)
        print(f"{n} moons, {count} random sets, most turns by two-sided moons:",
              {k: (worst[k], bound(n, k)) for k in sorted(worst)}, "(found, bound)")
    bits = lambda m: [p for p in range(8) if m >> p & 1]
    for n in (4, 5, 6):
        d = depth([bits(0xdf), bits(0x5b), bits(0x72)] + [bits(0x42)] * (n - 3))
        assert d == 4 * n - 5
        print(f"{n} moons: one family needs {d} = 4n - 5 turns")


if __name__ == "__main__":
    main()

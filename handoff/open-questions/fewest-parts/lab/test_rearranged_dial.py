"""Tests for research/spaces/rearranged_dial.md. Plain python3, under two minutes."""

import random
from itertools import permutations

from rearranged_dial import bit_reversal, check, check_additive, rev, sign_rank_two


def test_identity_is_cube_dial():
    for r in range(1, 5):
        rhos = [list(range(r))] * 3
        assert check((r, r, r), rhos, (0, 1, 2), all_intervals=(r <= 3)) == \
            list(range(1, r ** 3 + 1))


def test_bit_reversal():
    for L in range(0, 8):
        lengths, rhos, sig = bit_reversal(L)
        orders = check(lengths, rhos, sig, all_intervals=(L <= 4))
        assert orders == [1 + rev(p, L) for p in range(2 ** L)]


def test_random_rearrangements():
    rng = random.Random(1)
    for lengths in [(2, 3, 2), (3, 2, 4), (4, 4, 3), (5, 3, 3)]:
        for _ in range(3):
            rhos = [rng.sample(range(r), r) for r in lengths]
            sig = tuple(rng.sample(range(3), 3))
            orders = check(lengths, rhos, sig, all_intervals=False,
                           fixed=(_ == 0))
            rA, rB, rC = lengths
            # predicted list: value digits (i,j,k) sit at the rearranged position
            strides, s = [0, 0, 0], 1
            for t in reversed(sig):
                strides[t], s = s, s * lengths[t]
            want = [0] * (rA * rB * rC)
            for i in range(rA):
                for j in range(rB):
                    for k in range(rC):
                        pos = (rhos[0][i] * strides[0] + rhos[1][j] * strides[1]
                               + rhos[2][k] * strides[2])
                        want[pos] = 1 + rB * rC * i + rC * j + k
            assert orders == want


def test_additive_orders():
    rng = random.Random(2)
    for lengths in [(2, 2, 2), (3, 2, 3), (3, 3, 3)]:
        for _ in range(5):
            while True:
                g = [[rng.randrange(1000) for _ in range(r)] for r in lengths]
                sums = [a + b + c for a in g[0] for b in g[1] for c in g[2]]
                if len(set(sums)) == len(sums):
                    break
            orders = check_additive(lengths, g)
            rA, rB, rC = lengths
            want = [1 + rB * rC * i + rC * j + k for (i, j, k) in sorted(
                ((i, j, k) for i in range(rA) for j in range(rB) for k in range(rC)),
                key=lambda t: g[0][t[0]] + g[1][t[1]] + g[2][t[2]])]
            assert orders == want


def test_comparison_sign_rank():
    for d in range(1, 6):
        for p in permutations(range(d)):
            sign_rank_two(p)


if __name__ == "__main__":
    test_identity_is_cube_dial()
    test_bit_reversal()
    test_random_rearrangements()
    test_additive_orders()
    test_comparison_sign_rank()
    print("rearranged dial OK: identity r<=4, bit reversal L<=7, random rearrangements, additive orders")

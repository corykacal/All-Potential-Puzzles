"""Signatures missed by the order-seven census (research/spaces/order_seven.md)."""
from math import comb

listed = {(7, 8, 0), (7, 9, 0), (7, 10, 0), (8, 9, 0)}
for s in (7, 8):
    for v in range(4, 40):
        for g in range(20):
            e = 3 * (v - 1) + s + 3 * g
            f = 2 * (v - 1) + s + 2 * g
            if e <= comb(v, 2) and (v <= 8 or e <= 33 or f <= 25):
                if (s, v, g) not in listed:
                    print(f"omitted: s={s}, v={v}, g={g} gives e={e}, f={f}")

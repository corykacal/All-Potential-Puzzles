"""Small checks for push_plate.py."""
import itertools

from push_plate import run


def test_all_puzzles_with_up_to_three_positions():
    for n in (1, 2, 3):
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
        for bits in itertools.product((0, 1), repeat=len(pairs)):
            run(n, {p for p, b in zip(pairs, bits) if b})


if __name__ == "__main__":
    test_all_puzzles_with_up_to_three_positions()
    print("ok")

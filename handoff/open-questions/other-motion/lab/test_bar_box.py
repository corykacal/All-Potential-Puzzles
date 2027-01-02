"""Compare the solids of bar_box.py with the rules, for up to four bars."""
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bar_box import build, leaves, longest

random.seed(1)
for n, most in ((1, 1), (2, 2), (3, 2), (3, 3), (4, 2)):
    for _ in range(6):
        rules = [[{i for i in range(n) if i != j and random.random() < .5}
                  for _ in range(random.randint(0, most))] for j in range(n)]
        bars, wall = build(rules)
        for m in range(2 ** n):
            out = {i for i in range(n) if m >> i & 1}
            for j in set(range(n)) - out:
                assert leaves(bars, wall, out, j) == any(s <= out for s in rules[j]), (rules, out, j)
        assert longest(rules) < 2 * n
for n in range(1, 8):
    assert longest([[set(range(j))] for j in range(n)]) == 2 * n - 1
print("ok")

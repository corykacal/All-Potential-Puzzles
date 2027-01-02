"""Quick checks for limited_push.py. Run `python3 -B lab/test_limited_push.py`."""
from limited_push import breakers, carried, nested, no_circle, on_track, one_way, puzzles, snapped

counts = {}
for n in (2, 3):
    everything = list(puzzles(n))
    A = {Z for Z in everything if nested(Z)}
    B = {Z for Z in everything if no_circle(one_way(Z), (1 << n) - 1)}
    assert carried(n) == on_track(n) == A
    assert snapped(n) == B
    counts[n] = len(A), len(B)
assert counts == {2: (4, 4), 3: (38, 62)}
assert breakers((2, 4, 1)) == 1
assert breakers((6, 5, 3)) == 0
print("limited push checks passed")

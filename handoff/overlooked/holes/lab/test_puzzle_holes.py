"""python -B lab/test_puzzle_holes.py"""
from collections import deque
from itertools import combinations, product

import puzzle_holes as h


def river():
    """Wolf, goat, cabbage. Returns positions and neighbours. The farmer comes first."""
    spots = [s for s in product((0, 1), repeat=4) if not (s[1] == s[2] != s[0] or s[2] == s[3] != s[0])]

    def joined(s, t):
        moved = [i for i in (1, 2, 3) if s[i] != t[i]]
        return s[0] != t[0] and len(moved) <= 1 and all(s[i] == s[0] for i in moved)
    return {s: [t for t in spots if joined(s, t)] for s in spots}


def main():
    # every example has one known value for each choice, and no result closes it
    for name, text in h.EXAMPLES.items():
        kind = h.split(text)
        assert len(kind) == len(h.NAMES), name
        assert all(kind[a] in h.AXES[a] for a in h.NAMES), name
        assert not h.closed(kind) and not h.closed(kind, h.EASY), name

    everything = list(h.kinds())
    left = [k for k in everything if not h.closed(k)]
    easy = [k for k in left if h.closed(k, h.EASY)]
    assert (len(everything), len(easy), len(left) - len(easy)) == (10752, 192, 6816)
    assert len({h.kind_in_logic(k) for k in left}) == 4
    # no value is closed altogether
    assert all(any(k[a] == v for k in left) for a in h.NAMES for v in h.AXES[a])
    # nothing in the list counts its moves
    assert all(h.split(t)["task"] != "few" for t in h.EXAMPLES.values())

    # the river: seven crossings, one ring of six, nothing to fill it with
    near = river()
    edges = sum(map(len, near.values())) // 2
    assert (len(near), edges) == (10, 10)
    start, goal = (0, 0, 0, 0), (1, 1, 1, 1)
    far = {start: 0}
    queue = deque([start])
    while queue:
        s = queue.popleft()
        for t in near[s]:
            if t not in far:
                far[t] = far[s] + 1
                queue.append(t)
    assert far[goal] == 7 and len(far) == 10
    ring = dict(near)
    while any(len(v) < 2 for v in ring.values()):
        ring = {s: v for s, v in ring.items() if len(v) > 1}
        ring = {s: [t for t in v if t in ring] for s, v in ring.items()}
    assert len(ring) == 6 and all(len(v) == 2 for v in ring.values())
    assert not any(len(set(near[a]) & set(near[b])) > 1 for a, b in combinations(near, 2))
    assert not any(set(near[a]) & set(near[b]) for a in near for b in near[a])
    print("ok")


if __name__ == "__main__":
    main()

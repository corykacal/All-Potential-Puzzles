"""Longest shortest list that passes through the goal from every state of a puzzle without a trap.

A puzzle has N states outside the goal and every one is at most D pushes from the goal. The note
research/observation/hidden_puzzles_prior.md proves that N*D - D*(D-1)/2 pushes always suffice and
that a reversible puzzle needs them. This program checks the lower example for small N and D and
the upper bound on random puzzles. Run: python3 -B trap_free_list.py
"""
import random
from collections import deque


def shortest(moves, n):
    """Breadth-first search on sets of states that have not met the goal (state 0) yet."""
    start = frozenset(range(1, n + 1))
    seen, queue = {start}, deque([(start, 0)])
    while queue:
        states, k = queue.popleft()
        if not states:
            return k
        for m in moves:
            image = frozenset(m[s] for s in states) - {0}
            if image not in seen:
                seen.add(image)
                queue.append((image, k + 1))
    return None


def depth(moves, n):
    """Largest distance to the goal, or None if some state cannot reach it."""
    far, level = {0: 0}, 0
    while True:
        new = [s for s in range(1, n + 1) if s not in far
               and any(far.get(m[s]) == level for m in moves)]
        if not new:
            return level if len(far) == n + 1 else None
        level += 1
        for s in new:
            far[s] = level


def broom(n, d):
    """A corridor of d cells behind the goal whose last cell has n - d twins. Push i swaps the two
    ends of one doorway and is blocked everywhere else."""
    edges = [(i - 1, i) for i in range(1, d + 1)] + [(d - 1, i) for i in range(d + 1, n + 1)]
    moves = []
    for a, b in edges:
        m = list(range(n + 1))
        m[a], m[b] = b, a
        moves.append(m)
    return moves


def bound(n, d):
    return n * d - d * (d - 1) // 2


if __name__ == "__main__":
    for n in range(1, 11):
        for d in range(1, n + 1):
            moves = broom(n, d)
            assert depth(moves, n) == d
            assert shortest(moves, n) == bound(n, d), (n, d)
    print("the example needs exactly the bound for all 1 <= D <= N <= 10")
    rng, tried = random.Random(1), 0
    while tried < 20000:
        n = rng.randint(1, 7)
        moves = [[rng.choice([s, rng.randint(0, n)]) for s in range(n + 1)]
                 for _ in range(rng.randint(1, 4))]
        d = depth(moves, n)
        if d is None:
            continue
        tried += 1
        assert shortest(moves, n) <= bound(n, d)
    print("the bound holds for", tried, "random puzzles without a trap, N <= 7")

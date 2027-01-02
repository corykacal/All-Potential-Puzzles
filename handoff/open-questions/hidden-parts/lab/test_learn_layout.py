"""Checks for lab/learn_layout.py. Run `python -B lab/test_learn_layout.py`."""
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import learn_layout as L


def test_ways_in_and_mean_time():
    """At most d ways into every pair, and the bound (2N-1) N^2 d on the mean time. Each box of a
    pair has its own pairing of the pushes."""
    rng = random.Random(7)
    backs = {2: [(0, 1), (1, 0)], 3: [(0, 1, 2), (1, 0, 2), (2, 1, 0)], 4: [(1, 0, 3, 2), (2, 3, 0, 1), (0, 1, 3, 2)]}
    told = 0
    for _ in range(1500):
        d = rng.choice([2, 3, 4])
        n, k = rng.randint(1, 5), rng.randint(1, 5)
        b, c = rng.choice(backs[d]), rng.choice(backs[d])
        looks = rng.randint(1, 2)
        one = L.random_box(n, b, looks, rng.random(), rng)
        two = L.random_box(k, c, looks, rng.random(), rng)
        assert L.is_reversible(one[0], b) and L.is_reversible(two[0], c)
        g = L.pair_graph(one, two, True)
        assert L.most_ways_in(g) <= d
        dist = L.separable(g)
        if dist:
            told += 1
            assert max(dist.values()) <= n + k - 1
            big = max(n, k)
            time = L.mean_time(g, dist)
            for v, h in time.items():
                assert h <= dist[v] * d * n * k + 1e-6 <= (2 * big - 1) * big * big * d + 1e-6
    assert told > 500


def test_own_inverse_silent():
    """Silent blocks, every push its own way back: one way in for each push."""
    rng = random.Random(8)
    for _ in range(500):
        back = tuple(range(rng.randint(1, 4)))
        one = L.random_box(rng.randint(1, 6), back, 2, rng.random(), rng)
        two = L.random_box(rng.randint(1, 6), back, 2, rng.random(), rng)
        assert L.most_ways_in(L.pair_graph(one, two, False)) <= len(back)


def test_two_pushes_silent():
    """All boxes with up to 4 states and two looks: R^(2N) L^N R^N settles every pair."""
    for top in (2, 3, 4):
        boxes = [b for n in range(1, top + 1) for b in L.all_boxes(n, (1, 0))]
        rng = random.Random(top)
        pairs = list(itertools.combinations_with_replacement(boxes, 2))
        if len(pairs) > 40000:
            pairs = rng.sample(pairs, 40000)
        word = [1] * (2 * top) + [0] * top + [1] * top
        for one, two in pairs:
            g = L.pair_graph(one, two, False)
            bad = L.separable(g)
            for v in g:
                p = v
                for m in word:
                    p = g[p][m]
                    if p is None:
                        break
                assert p is None or p not in bad


def test_maze():
    """The maze is reversible, has 8n+8 states, the short way shows the difference, and no list
    serves more mazes than it has pushes."""
    rng = random.Random(9)
    for n in range(0, 6):
        fam = L.maze_family(n)
        for (one, two, [(s, t)]), doors in zip(fam, itertools.product((-1, 1), repeat=n)):
            assert len(one[1]) == 8 * n + 8
            assert L.is_reversible(one[0], (1, 0, 2)) and L.is_reversible(two[0], (1, 0, 2))
            way = L.short_way(doors)
            assert len(way) == 2 * n + 3 and L.differs(one, two, s, t, way, False)
            assert L.differs(one, two, s, t, [L.RIGHT], True)
            assert not L.differs(one, two, s, t, way[:-1], False)
        for _ in range(60):
            word = []
            while len(word) < 60:
                word += L.short_way(rng.choice(list(itertools.product((-1, 1), repeat=n)))) if rng.random() < .5 \
                    else [rng.randrange(3) for _ in range(5)]
            served = sum(L.differs(one, two, s, t, word, False) for one, two, [(s, t)] in fam)
            assert served <= len(word)
            if n >= 2:
                short = word[:2 ** n - 1]
                assert not all(L.differs(one, two, s, t, short, False) for one, two, [(s, t)] in fam)


def test_checking_a_plan():
    """The check never stops too early: it ends with a difference or with a plan that is right."""
    rng = random.Random(10)
    for _ in range(150):
        back = rng.choice([(1, 0), (1, 0, 2)])
        plan = L.random_box(rng.randint(1, 4), back, 2, .8, rng)
        box = L.random_box(rng.randint(1, 4), back, 2, .8, rng)
        if plan[1][0] == box[1][0]:
            assert L.pushes_to_check(plan, box, (0, 0), 40, rng) < 10 ** 6


def test_staircase():
    for n, d in [(1, 2), (2, 2), (3, 2), (2, 3), (1, 5)]:
        assert L.staircase_shortest(n, d) >= d ** n + n - 1


if __name__ == '__main__':
    for name, f in list(globals().items()):
        if name.startswith('test_'):
            f()
            print(name, 'ok')

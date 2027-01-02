"""Tests for dial_stops.py. Run: python -B lab/test_dial_stops.py"""
import itertools
import os
import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dial_stops as ds


def random_machine(rng, size, steps=8, touching=None, rules=None, slider=True):
    """Dials and sliders with clicks and arcs on a grid of 1/steps."""
    names = "ABCDE"[:size]
    dials, sliders = {}, {}
    for n in names:
        clicks = [Fr(k, steps) for k in range(steps) if rng.random() < 0.35] or [Fr(0)]
        if slider and rng.random() < 0.3:
            sliders[n] = {"clicks": clicks, "from": 0, "to": 1}
        else:
            dials[n] = {"clicks": clicks}
    out = []
    for i, j in itertools.combinations(names, 2):
        for _ in range(rng.randint(0, 3) if rules is None else rules):
            a, c = rng.randrange(steps), rng.randrange(steps)
            out.append((i, Fr(a, steps), Fr(a + rng.randint(1, steps - 2), steps),
                        j, Fr(c, steps), Fr(c + rng.randint(1, steps - 2), steps)))
    return ds.Machine(dials, out, sliders, touching or rng.choice(["allowed", "blocked"]))


def test_examples():
    m = ds.three_dials()
    kind, motion = m.verdict()
    assert kind == "no" and len(motion) == 4
    assert all(ds.without(m, p.name).verdict()[0] == "kit" for p in m.parts)
    assert ds.Machine.verdict(m.with_stops())[0] == "kit"
    assert ds.crossbars("2/5").verdict()[0] == "no"
    assert ds.crossbars("1/2").verdict()[0] == "no"
    assert ds.crossbars("51/100").verdict()[0] == "kit"


def test_chain():
    for n in (3, 4, 5):
        m = ds.chain(n)
        assert m.verdict()[0] == "no"
        for p in m.parts:
            assert ds.without(m, p.name).verdict()[0] in ("kit", "machine")


def test_neighbors_compare():
    """Of two neighboring cells one blocks at least as much as the other."""
    rng = random.Random(1)
    for _ in range(300):
        m = random_machine(rng, 3)
        for i, p in enumerate(m.parts):
            for k in range(p.n):
                for o in p.beside(k):
                    if o is not None:
                        a, b = m.rows[i][k], m.rows[i][o]
                        assert a <= b or b <= a


def jump_moves(m):
    """All parts at once to neighboring cells. Either all that move leave a mark or all reach one."""
    def moves(c):
        for d in itertools.product(*([c[i]] + [k for k in p.beside(c[i]) if k is not None]
                                     for i, p in enumerate(m.parts))):
            kinds = {m.parts[i].cells[c[i]][0] == m.parts[i].cells[c[i]][1]
                     for i in range(len(c)) if c[i] != d[i]}
            if len(kinds) == 1 and m.legal(d):
                yield None, d
    return moves


def same_partition(a, b):
    return len(set(zip(a.values(), (b[k] for k in a)))) == len(set(a.values())) == len(set(b.values()))


def test_one_at_a_time():
    rng = random.Random(2)
    for _ in range(120):
        m = random_machine(rng, 3, steps=5)
        cells = m.arrangements()
        assert same_partition(m.components(cells, m.cell_moves), m.components(cells, jump_moves(m)))


def stuck_somewhere(m, i):
    """Look for a machine of dial i and at most two partners that do not meet, with dial i stuck."""
    p = m.parts[i]
    for a in range(p.n):
        taken = [y for y in {y for r in m.rows[i] for y in r} if y not in m.rows[i][a]]
        for pair in itertools.combinations_with_replacement(taken + [None], 2):
            seen, todo = {a}, [a]
            while todo:
                for k in set(p.beside(todo.pop())) - {None}:
                    if k not in seen and not any(y in m.rows[i][k] for y in pair):
                        seen.add(k)
                        todo.append(k)
            if not seen & set(p.click_cells):
                return True
    return False


def test_the_test():
    """Rounding, valleys and never being stuck are the same, and two partners at a time decide."""
    rng = random.Random(3)
    passed = failed = 0
    for _ in range(250):
        m = random_machine(rng, 4, steps=6)
        for i, p in enumerate(m.parts):
            ok = m.passes(i)
            passed, failed = passed + ok, failed + (not ok)
            assert ok == all(m.rounding(i, a) is not None for a in range(p.n))
            assert ok == (not stuck_somewhere(m, i))
            small = []
            for gone in range(4):
                if gone != i:
                    k = ds.without(m, m.parts[gone].name)
                    small.append(k.passes(k.index[p.name]))
            assert ok == all(small)
            assert m.with_stops().passes(i)
    assert passed > 50 and failed > 50


def test_capture():
    """Clicks that pass the test join what continuous motion joins. They keep the Euler number."""
    rng = random.Random(4)
    used = shapes = other = 0
    while used < 150:
        m = random_machine(rng, rng.choice([2, 3, 3]), steps=5)
        if not all(m.passes(i) for i in range(len(m.parts))):
            m = m.with_stops()
        assert m.verdict()[0] == "kit"
        whole = m.at_clicks()
        smooth, click = m.components(whole, m.cell_moves), m.components(whole, m.click_moves)
        assert same_partition({c: smooth[c] for c in whole}, click)
        everything = m.components(m.arrangements(), m.cell_moves)
        assert {everything[c] for c in whole} == set(everything.values())
        if m.touching == "allowed":
            assert m.euler() == m.click_euler()
            shapes += 1
            other += m.euler() != 1
        used += 1
    assert shapes > 40 and other > 10


def test_mesh():
    """(n - 1) Q + 1 single turns, with Q the travel divided by the play, rounded up."""
    for n, width, longest in ((2, 1, 7), (2, 3, 13), (3, 2, 9), (3, 4, 13), (4, 3, 7)):
        for length in range(1, longest):
            q = -(-length // width)
            assert ds.mesh_turns(n, width, length) == (n - 1) * q + 1, (n, width, length)


if __name__ == "__main__":
    for name, f in list(globals().items()):
        if name.startswith("test_"):
            f()
            print("ok", name)

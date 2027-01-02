"""Checks for fair_forms.py and for the statements of research/universal/fair_transformations.md.

Run `python -B lab/test_fair_forms.py`, and add `--full` for all puzzles with four positions.
"""
import random
import sys

import fair_forms as F


def union(a, b):
    (am, ag), (bm, bg) = a, b
    n = len(am)
    return am + [m << n for m in bm], ag | bg << n


def staying(n):
    """All puzzles on n positions in which a solved puzzle stays solved."""
    for moves, goals in F.puzzles(n, False, False):
        if all(moves[g] & ~goals == 0 for g in F.bits(goals)):
            yield moves, goals


def check_kind_is_complete(top):
    """Two positions are loosely the same exactly when their kinds agree, by matching with the ladder."""
    count = 0
    for n in range(1, top + 1):
        rungs = F.ladder(n)
        for p in staying(n):
            classes = F.loose(*union(p, rungs))
            assert len(set(classes[n:])) == n + 1
            assert classes[:n] == [classes[n + k] for k in F.kinds(*p)]
            count += 1
    return count


def check_ladder_sizes(top):
    for n in range(2, top):
        moves, goals = F.ladder(n)
        assert F.kinds(moves, goals) == list(range(n + 1))
        reached = F.closure(moves)[n]
        assert bin(reached).count("1") == n
        assert reached == (1 << n + 1) - 1 - (1 << n - 1)


def check_joins(top):
    for m in range(top):
        for n in range(top):
            assert F.join_kind("both", m, n) == F.both_formula(m, n)
            assert F.join_kind("either", m, n) == F.either_formula(m, n)
            assert F.join_kind("then", m, n) == F.then_formula(m, n)
            if min(m, n) >= 2:
                assert F.both_formula(m, n) >= max(m, n)
            if min(m, n) >= 3:
                assert F.either_formula(m, n) >= max(m, n)
    assert F.raw_kinds([F.both_formula], 60) == [2, 3, 4, 6]
    assert F.raw_kinds([F.either_formula], 60) == [2, 3, 4, 5, 7]
    assert F.raw_kinds([F.both_formula, F.either_formula], 60) == [2, 3, 4]
    assert F.raw_kinds([F.both_formula, F.either_formula, F.then_formula], 60) == [2, 3]


def check_join_of_real_puzzles(rounds, rng):
    """The kind of a joined puzzle depends on the kinds of its parts only."""
    def sample():
        n = rng.randrange(1, 5)
        goals = rng.randrange(1 << n)
        rate = rng.choice((0.2, 0.4, 0.6))
        moves = [0 if goals >> p & 1 else sum(1 << q for q in range(n) if rng.random() < rate)
                 for p in range(n)]
        return moves, goals
    for _ in range(rounds):
        a, b = sample(), sample()
        n = len(b[0])
        ka, kb = F.kinds(*a), F.kinds(*b)
        for join, rule in ((F.both, F.both_formula), (F.either, F.either_formula)):
            kinds = F.kinds(*stop(join(a, b)))
            assert kinds == [rule(x, y) for x in ka for y in kb]
        start = rng.randrange(n)
        kinds = F.kinds(*F.then(a, b, start))
        assert kinds[:len(ka)] == [F.then_formula(x, kb[start]) for x in ka]


def stop(puzzle):
    moves, goals = puzzle
    return [0 if goals >> p & 1 else m for p, m in enumerate(moves)], goals


def check_undoable(top):
    """If all moves can be undone there is one kind with stopped play and one class with free play."""
    for n in range(1, top + 1):
        for moves, goals in F.puzzles(n, False, True):
            kinds = F.kinds(*stop((moves, goals)))
            reach = F.closure(moves)
            pair = F.loose(*union((moves, goals), ([2, 1], 2)))
            for p in range(n):
                solvable = reach[p] & goals != 0
                solved = goals >> p & 1
                assert kinds[p] == (0 if solved else 2 if solvable else 1)
                if solvable and not solved:
                    assert pair[p] == pair[n]
            assert F.tight(moves, goals) == F.loose(moves, goals)


def check_fair_counts(full):
    known = {(True, False): [3, 4, 34, 1072], (True, True): [3, 2, 8, 60],
             (False, False): [4, 20, 584, 58536], (False, True): [4, 8, 60, 692]}
    for (stops, undo), row in known.items():
        for n in range(1, 5 if full or undo else 4):
            tally = F.count_fair(n, stops, undo)
            assert sum(tally.values()) == row[n - 1], (stops, undo, n, tally)
            if stops and not undo:
                assert tally[n - 1] == 2 ** (n * (n - 1) // 2)
            if stops and undo and n > 1:
                assert tally[n - 1] == 2 ** (n - 1)


def tight_kind(moves, goals, p):
    """The nested set that stands for a position when walks may not leave the class on the way."""
    color = F.tight(moves, goals)
    known = {}

    def name(p):
        if goals >> p & 1:
            return "solved"
        if color[p] not in known:
            seen, todo, out = {p}, [p], set()
            while todo:
                for q in F.bits(moves[todo.pop()]):
                    if color[q] != color[p]:
                        out.add(q)
                    elif q not in seen:
                        seen.add(q)
                        todo.append(q)
            known[color[p]] = frozenset(map(name, out))
        return known[color[p]]
    return name(p)


def check_tight(rounds, rng):
    counts, types = F.tight_counts(2)
    assert counts == [2, 4, 10, 970]
    found = set()
    for n in range(1, 5):
        for moves, goals in F.puzzles(n, True, False):
            if goals & goals - 1 or goals & 1:
                continue
            found.add(tight_kind(moves, goals, 0))
    assert found <= types | {"solved"}
    # With four positions every nested set whose smallest form has at most four positions appears.
    def size(t, seen):
        if t not in seen:
            seen.add(t)
            if t != "solved":
                for u in t:
                    size(u, seen)
        return len(seen)
    assert {t for t in types if t != "solved" and size(t, set()) <= 4} == found
    for _ in range(rounds):
        puzzle = []
        for _ in range(2):
            n = rng.randrange(2, 6)
            puzzle.append(([0] + [sum(1 << q for q in range(n) if rng.random() < .35)
                                  for p in range(1, n)], 1))
        a, b = puzzle
        color = F.tight(*union(a, b))
        for p in range(len(a[0])):
            for q in range(len(b[0])):
                same = color[p] == color[len(a[0]) + q]
                assert same == (tight_kind(*a, p) == tight_kind(*b, q))


def check_factor():
    for m in range(1, 9):
        for n in range(1, 9):
            assert F.least_factor(m, n) == -(-max(m, n) // min(m, n))
    assert (1, 2) in F.within(2, F.corridor(1), F.corridor(2))
    assert (2, 4) in F.within(2, F.corridor(2), F.corridor(4))
    assert (1, 4) not in F.within(2, F.corridor(1), F.corridor(4))


def check_imitation():
    """Two-way imitation with stretching sees solved, lost and the rest only."""
    for n in range(1, 4):
        for moves, goals in staying(n):
            reach = F.closure(moves)
            match = {(p, q) for p in range(n) for q in range(n) if (goals >> p & 1) == (goals >> q & 1)}
            while True:
                good = {(p, q) for p, q in match
                        if all(any((r, t) in match for t in F.bits(reach[q])) for r in F.bits(reach[p]))}
                if good == match:
                    break
                match = good
            sort = [0 if goals >> p & 1 else 2 if reach[p] & goals else 1 for p in range(n)]
            for p in range(n):
                for q in range(n):
                    assert ((p, q) in match and (q, p) in match) == (sort[p] == sort[q])


def check_pegs():
    assert {F.peg_kind(5, h, False) for h in range(15)} == {4}
    assert [F.peg_kind(5, h, True) for h in range(15)] == [3, 3, 3, 4, 1, 4, 3, 1, 1, 3, 3, 3, 4, 3, 3]


def solution_lengths(moves, goals, top):
    now, out = 1, set()
    for k in range(top):
        if now & goals:
            out.add(k)
        new = 0
        for p in F.bits(now):
            new |= moves[p]
        now = new
    return out


def check_lengths(top):
    """With undoable moves the solution lengths are two rays of step two, or only the length 0."""
    for n in range(1, top + 1):
        for moves, goals in F.puzzles(n, False, True):
            lengths = solution_lengths(moves, goals, 20)
            if not moves[0]:
                assert lengths <= {0}
            for odd in (0, 1):
                ray = [k for k in lengths if k % 2 == odd]
                if ray and moves[0]:
                    assert ray == list(range(min(ray), 20, 2)) or sorted(ray) == list(range(min(ray), 20, 2))


def main():
    full = "--full" in sys.argv
    rng = random.Random(7)
    print("puzzles compared with the ladder:", check_kind_is_complete(4 if full else 3))
    check_ladder_sizes(40)
    check_joins(24)
    check_join_of_real_puzzles(300, rng)
    check_undoable(4)
    check_fair_counts(full)
    check_tight(300, rng)
    check_factor()
    check_imitation()
    check_lengths(4)
    check_pegs()
    print("all checks passed")


if __name__ == "__main__":
    main()

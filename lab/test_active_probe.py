"""No-reset identification and escape. See research/observation/active_probe.md.

Run with py -3 -B lab/test_active_probe.py. Python 3.10+, standard library.
"""

from functools import cache
from itertools import permutations
import unittest

if __package__:
    from .test_face_twin_census import INDEX, twins
else:
    from test_face_twin_census import INDEX, twins


G, OPEN = 64, 63
BITS = tuple(1 << i for i in range(7))
NAMES = ("H", *map("".join, permutations("456")))
BOARDS = tuple(twins())
ALL = (1 << len(BOARDS)) - 1


def lights(digits):
    return sum(1 << (int(x) - 1) for x in digits)


def permits(state):
    """Bitset of hidden boards allowing this visible setting."""
    if not state:
        return 0
    if not state & G or state.bit_count() <= 3:
        return ALL
    if state.bit_count() != 4:
        return 0
    triple = tuple(i for i in range(1, 7) if state & (1 << (i - 1)))
    return sum(1 << i for i, board in enumerate(BOARDS) if board & INDEX[triple])


ALLOWED = tuple(map(permits, range(128)))
TESTS = tuple((y, mask, tuple(y ^ b for b in BITS if y & b))
              for y, mask in enumerate(ALLOWED) if mask not in (0, ALL))


def unit_budget(goal, budget):
    """One toggle per step, independently of the profile computation."""
    @cache
    def win(boards, state, left):
        if goal is not None and (state ^ goal).bit_count() > left:
            return False
        if boards.bit_count() == 1 and (goal is None or state == goal):
            return True
        if left == 0:
            return False
        for bit in BITS:
            target = state ^ bit
            yes = boards & ALLOWED[target]
            no = boards ^ yes
            if (yes and win(yes, target, left - 1)
                    and (not no or win(no, state, left - 1))):
                return True
        return False

    result = win(ALL, G, budget)
    win.cache_clear()
    return result


def dominates(a, b):
    """Smaller suffix maxima are better. A missing entry means no such leaf."""
    return len(a) <= len(b) and all(x <= y for x, y in zip(a, b))


def combine(yes, no, approach, on_success):
    """Entry j is the largest retreat count conditional on at least j blocks."""
    return tuple(approach + max(
        yes[i] + on_success if i < len(yes) else -1,
        no[max(i - 1, 0)] if i <= len(no) else -1,
    ) for i in range(max(len(yes), 1 + len(no))))


def frontier(copies=1, questions=6):
    """All nondominated profiles. Copies have a single shared hidden board."""
    @cache
    def solve(boards, settings, remaining):
        count = boards.bit_count()
        if count == 1:
            return ((0,),)
        if count > 1 << remaining:
            return ()
        answers = []
        for y, mask, approaches in TESTS:
            yes = boards & mask
            no = boards ^ yes
            if not (yes and no):
                continue
            for i, x in enumerate(settings):
                if i and settings[i - 1] == x:
                    continue
                other = settings[:i] + settings[i + 1:]
                good = solve(yes, tuple(sorted(other + (y,))), remaining - 1)
                if not good:
                    continue
                for p in approaches:
                    bad = solve(no, tuple(sorted(other + (p,))), remaining - 1)
                    approach = ((x ^ p) & (p ^ OPEN)).bit_count()
                    on_success = int(bool((y ^ p) & G))
                    for a in good:
                        for b in bad:
                            v = combine(a, b, approach, on_success)
                            if any(dominates(o, v) for o in answers):
                                continue
                            answers = [o for o in answers if not dominates(v, o)]
                            answers.append(v)
        return tuple(sorted(answers))

    result = solve(ALL, (G,) * copies, questions)
    solve.cache_clear()
    return result


# Each node sets the first two digits, then tries the third.
# The two children follow successful and blocked attempts respectively.
PLANS = {
    "A": ("451", ("142", "645", "654"),
          ("452", ("241", "465", "564"),
           ("453", ("341", "456", "546"), "H"))),
    "B": ("241", ("143", ("342", "H", ("345", "456", "465")),
                   ("145", "645", "546")), ("245", "564", "654")),
    "C": ("241", ("143", ("132", ("125", "456", "465"), "H"),
                   ("145", "645", "546")), ("245", "564", "654")),
    "D": ("241", ("123", ("135", ("352", ("234", "645", "465"),
                                   "546"), "456"), "H"), ("245", "564", "654")),
}


def play(plan, board, copies=1):
    """Replay every toggle, putting an accepted triple aside if a spare exists."""
    states = [G] * copies
    active = retreats = blocks = strokes = questions = 0
    hidden = 1 << board

    def toggle(i, bit):
        nonlocal retreats, blocks, strokes
        y = states[i] ^ bit
        if not ALLOWED[y] & hidden:
            blocks += 1
            return False
        states[i] = y
        retreats += int(bool((y ^ OPEN) & bit))
        strokes += 1
        return True

    def align(i, target):
        if target == OPEN and states[i] == G and not toggle(i, 1):
            raise AssertionError("An unused panel must accept a first number")
        for bit in (G, *BITS[:-1]):
            if (states[i] ^ target) & bit and not toggle(i, bit):
                raise AssertionError("Unexpected block during alignment")

    while not isinstance(plan, str):
        digits, yes, no = plan
        align(active, G | lights(digits[:2]))
        questions += 1
        passed = toggle(active, lights(digits[2]))
        if passed and active + 1 < copies:
            active += 1
        plan = yes if passed else no
    if plan != NAMES[board]:
        raise AssertionError((plan, NAMES[board]))
    before_finish = strokes + blocks
    for i in range(copies):
        align(i, OPEN)
    if strokes != 7 * copies + 2 * retreats:
        raise AssertionError("Wrong final travel")
    return retreats, blocks, questions, before_finish


def plan_profile(key, copies=1):
    runs = [play(PLANS[key], board, copies) for board in range(len(BOARDS))]
    return tuple(max(r for r, f, _, _ in runs if f >= i)
                 for i in range(1 + max(f for _, f, _, _ in runs)))


class ActiveProbe(unittest.TestCase):
    def test_tactile_map(self):
        self.assertEqual(len(TESTS), 20)
        for board, name in enumerate(NAMES):
            for y, mask, _ in TESTS:
                a, b = y & 7, y & 56
                if a in (0, 7):
                    expected = (a == 0) == (name == "H")
                else:
                    one = a.bit_count() == 1
                    row = (a if one else 7 ^ a).bit_length()
                    col = (56 ^ b if one else b).bit_length()
                    dot = name != "H" and int(name[row - 1]) == col
                    expected = dot == one
                self.assertEqual(bool(mask & (1 << board)), expected)

    def test_unit_costs(self):
        for goal, n in ((None, 7), (G, 10), (OPEN, 12)):
            self.assertFalse(unit_budget(goal, n - 1))
            self.assertTrue(unit_budget(goal, n))

    def test_plans(self):
        for key, n in zip("ABCD", (4, 4, 4, 5)):
            runs = [play(PLANS[key], board) for board in range(len(BOARDS))]
            self.assertEqual(max(run[2] for run in runs), n)
            if key == "A":
                self.assertEqual(max(run[3] for run in runs), 7)
        self.assertEqual([plan_profile(k) for k in "ABCD"], [
            (1, 1, 1, 1), (2, 2, 2), (3, 3, 1), (4, 4, 0)])

    def test_one_panel(self):
        self.assertEqual(frontier(1, 3), ())
        for questions, plans in ((4, "ABC"), (5, "ABCD"), (6, "ABCD")):
            self.assertEqual(frontier(1, questions),
                             tuple(plan_profile(k) for k in plans))

    def test_shared_secret(self):
        expected = ((0, 0, 0, 0), (1, 1, 1), (2, 2, 0))
        self.assertEqual(tuple(plan_profile(k, 2) for k in "ABC"), expected)
        self.assertEqual(frontier(2), expected)
        self.assertEqual(plan_profile("B", 3), (0, 0, 0))


if __name__ == "__main__":
    unittest.main()

"""Run from the repository root with python -B -m unittest lab.test_hidden_box."""

import random
import unittest
from itertools import combinations, permutations, product

if __package__:
    from .hidden_box import (EXAMPLES, Box, Solution, answers, check_caught, fewest_colours,
                             fewest_windows, first_looks, fixed_list, read_box, smallest_caught,
                             tool_box)
else:
    from hidden_box import (EXAMPLES, Box, Solution, answers, check_caught, fewest_colours,
                            fewest_windows, first_looks, fixed_list, read_box, smallest_caught,
                            tool_box)


def wins(box, belief, n, feel):
    """Can n pushes surely win? Plain recursion, without the solver."""
    if belief <= box.goal:
        return True
    return n > 0 and any(all(wins(box, p, n - 1, feel) for p in answers(box, m, belief, feel).values())
                         for m in box.pushes)


def random_box(r, states, pushes, take_back=False, looks=1, windows=0):
    """A random box. With take_back every push is its own way back, except into the two ends."""
    names = [f"s{i}" for i in range(states)]
    ends = ["won", "lost"]
    go = {}
    for m in range(pushes):
        if take_back:
            left = names[:]
            r.shuffle(left)
            while left:
                s, kind = left.pop(), r.random()
                if kind < 0.35 and left:
                    t = left.pop()
                    go[s, m], go[t, m] = t, s
                elif kind < 0.65:
                    go[s, m] = r.choice(ends)
        else:
            for s in names:
                if r.random() < 0.7:
                    go[s, m] = r.choice(names + ends)
    look = {s: str(r.randrange(looks)) for s in names} | {"won": "open", "lost": "shut"}
    shown = {f"w{i}": [s for s in names if r.random() < 0.5] for i in range(windows)}
    box = Box("random", names + ends, range(pushes), go, look, names, ["won"], shown)
    start = [s for s in names if s in box.alive]
    return Box("random", names + ends, range(pushes), go, look, start, ["won"], shown) if start else None


def careful_words(box, group):
    """All tuples of states that careful pushes reach from a set of states, as long as all answers
    are the same. Returns these tuples, whether an answer can differ, and whether all can win."""
    first = tuple(sorted(group))
    seen, todo, differ, win = {first}, [first], False, False
    while todo:
        now = todo.pop()
        win = win or all(s in box.goal for s in now)
        for m in box.pushes:
            new = tuple(box.step(m, s) for s in now)
            if not all(s in box.alive for s in new):
                continue
            if len({((s, m) in box.go, box.look[t]) for s, t in zip(now, new)}) > 1:
                differ = True
            elif new not in seen:
                seen.add(new)
                todo.append(new)
    return seen, differ, win


def stuck_sets(box):
    for group in first_looks(box):
        for size in range(1, len(group) + 1):
            for part in combinations(sorted(group), size):
                seen, differ, win = careful_words(box, part)
                if not differ and not win:
                    yield part, seen


def one_chance(m):
    """m starts that look alike, and one right push for each."""
    names = [f"s{i}" for i in range(m)]
    go = {(s, j): "won" if i == j else "lost" for i, s in enumerate(names) for j in range(m)}
    look = {s: "-" for s in names} | {"won": "open", "lost": "-"}
    return Box("one chance", names + ["won", "lost"], range(m), go, look, names, ["won"],
               {f"w{i}": [s] for i, s in enumerate(names)})


def hand_box(n):
    """Parts in a hidden order. Each part opens with the part found just before, and the hand holds
    one thing at a time. Part 0 is the bare hand. Push ("take", h) costs one push."""
    states, go, look, start, goal = [], {}, {}, [], []
    for order in permutations(range(1, n + 1)):
        chain = (0,) + order
        for k in range(n + 1):
            for hand in chain[:k + 1]:
                s = (order, k, hand)
                states.append(s)
                look[s] = (frozenset(order[:k]), hand)
                for h in chain[:k + 1]:
                    if h != hand:
                        go[s, ("take", h)] = (order, k, h)
                if k < n and hand == chain[k]:
                    go[s, ("try", order[k])] = (order, k + 1, hand)
                if k == n:
                    goal.append(s)
        start.append((order, 0, 0))
    pushes = [("take", h) for h in range(n + 1)] + [("try", x) for x in range(1, n + 1)]
    return Box("one hand", states, pushes, go, look, start, goal)


def sweep(n, opens):
    """Try the part in hand on everything that is left, then take the next one. Returns the number
    of pushes, or None when a part can't be found."""
    found, queue, used, count = [], [0], 0, 0
    left = list(range(1, n + 1))
    while left:
        if used == len(queue):
            return None
        h = queue[used]
        count += used > 0
        used += 1
        for x in left[:]:
            count += 1
            if (h, x) in opens:
                left.remove(x)
                found.append(x)
                queue.append(x)
    return count


class HiddenBox(unittest.TestCase):
    def test_examples(self):
        want = {"coin": (False, None, None, None), "pin": (True, 4, 4, None), "pit": (True, 4, 5, 5),
                "flap": (True, 4, 4, None), "tools": (True, 6, 6, 7)}
        for name, (fair, felt, hush, fixed) in want.items():
            box = EXAMPLES[name]()
            a, b, w = Solution(box), Solution(box, feel=False), fixed_list(box)
            self.assertEqual((a.fair(), a.pushes(), b.pushes(), w and len(w)), (fair, felt, hush, fixed))
        self.assertEqual(fewest_windows(EXAMPLES["coin"]()), ("peephole",))
        self.assertTrue(EXAMPLES["pit"]().take_back())
        self.assertFalse(EXAMPLES["pit"]().reversible())

    def test_care_can_spoil_without_a_way_back(self):
        """Passing the flap is no trap, but without the mark the box is lost."""
        box = EXAMPLES["flap"]()
        first = first_looks(box)[0]
        self.assertTrue(Solution(box).fair())
        behind, = answers(box, "flap", first).values()
        self.assertTrue(behind <= box.alive)
        self.assertFalse(Solution(box, True, [behind]).fair())

    def test_solver_against_recursion(self):
        r = random.Random(1)
        for _ in range(400):
            box = random_box(r, 3, 3, looks=2)
            if not box:
                continue
            for feel in (True, False):
                got = Solution(box, feel)
                for k in got.next:
                    for n in range(4):
                        self.assertEqual(wins(box, k, n, feel), got.cost.get(k, 99) <= n)
                if not got.fair():
                    k = smallest_caught(box, feel)
                    self.assertTrue(check_caught(box, Solution(box, feel, [k]).caught(), feel))

    def test_never_spoiled_means_no_trap(self):
        r = random.Random(2)
        for _ in range(400):
            box = random_box(r, 4, 2, looks=2)
            if not box:
                continue
            seen, todo = set(), first_looks(box)
            while todo:
                k = todo.pop()
                if k not in seen:
                    seen.add(k)
                    for m in box.pushes:
                        todo.extend(answers(box, m, k).values())
            never = all(Solution(box, True, [k]).fair() for k in seen)
            self.assertEqual(never, not box.traps())

    def test_stuck_sets_and_windows(self):
        """Fair means no stuck set, careful pushes never spoil, and windows must hit every stuck set."""
        r, unfair, chosen = random.Random(3), 0, 0
        for _ in range(500):
            box = random_box(r, 5, 3, take_back=True, windows=3)
            if not box:
                continue
            self.assertTrue(box.take_back())
            stuck = list(stuck_sets(box))
            fair = Solution(box).fair()
            self.assertEqual(fair, not stuck)
            unfair += not fair
            hits = [{w for w, shown in box.windows.items()
                     if any(len({s in shown for s in now}) > 1 for now in seen)} for _, seen in stuck]
            for size in range(4):
                for w in combinations(box.windows, size):
                    good = Solution(box.with_windows(w)).fair()
                    self.assertEqual(good, all(h & set(w) for h in hits))
                    chosen += good and not fair
            if fair:
                seen, todo = set(), first_looks(box)
                while todo:
                    k = todo.pop()
                    if k in seen:
                        continue
                    seen.add(k)
                    self.assertTrue(Solution(box, True, [k]).fair())
                    for m in box.pushes:
                        if all(box.step(m, s) in box.alive for s in k):
                            todo.extend(answers(box, m, k).values())
        self.assertGreater(unfair, 50)
        self.assertGreater(chosen, 50)

    def test_colours(self):
        for m in range(1, 5):
            self.assertEqual(fewest_colours(one_chance(m))[0], m)
            self.assertEqual(len(fewest_windows(one_chance(m))), m - 1)
        r = random.Random(4)
        for _ in range(150):
            box = random_box(r, 4, 2)
            if box:
                self.assertLessEqual(fewest_colours(box)[0], 2)

    def test_fewest_windows_is_a_hitting_set(self):
        r = random.Random(5)
        for _ in range(60):
            sets = [{u for u in range(4) if r.random() < 0.5} or {0} for _ in range(4)]
            states, go, look, start = ["won", "lost"], {}, {"won": "open", "lost": "-"}, []
            for j, _ in enumerate(sets):
                for b in (0, 1):
                    s = (j, b)
                    states.append(s)
                    start.append(s)
                    look[s] = f"door {j}"
                    go[s, b], go[s, 1 - b] = "won", "lost"
            shown = {f"w{u}": [(j, 1) for j, f in enumerate(sets) if u in f] for u in range(4)}
            box = Box("doors", states, [0, 1], go, look, start, ["won"], shown)
            least = next(k for k in range(5) for c in combinations(range(4), k)
                         if all(f & set(c) for f in sets))
            self.assertEqual(len(fewest_windows(box)), least)

    def test_tools(self):
        for n, felt, fixed in ((1, 1, 1), (2, 3, 3), (3, 6, 7), (4, 10, 12)):
            box = tool_box(n)
            self.assertEqual((Solution(box).pushes(), len(fixed_list(box))), (felt, fixed))
            self.assertFalse(box.traps())

    def test_one_tool_in_the_hand(self):
        for n in (1, 2, 3):
            self.assertEqual(Solution(hand_box(n)).pushes(), n * (n + 1) // 2 + n - 1)
            pairs = [(h, x) for h in range(n + 1) for x in range(1, n + 1) if h != x]
            worst = 0
            for bits in product((0, 1), repeat=len(pairs)):
                count = sweep(n, {p for p, b in zip(pairs, bits) if b})
                worst = max(worst, count or 0)
            self.assertEqual(worst, n * (n + 1) // 2 + n - 1)

    def test_bad_input(self):
        for text in ("state a start", "state a start\nstate a goal", "state a start goal\na x -> b",
                     "state a start goal\nhello"):
            with self.assertRaises(ValueError):
                read_box(text)


if __name__ == "__main__":
    unittest.main()

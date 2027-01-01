"""Independent crossing diagrams and local move checks for One Bight."""
from collections import Counter, deque
from itertools import product
import unittest

if __package__:
    from . import hand_bight as game
else:
    import hand_bight as game


def diagram(word):
    """Record actual strand labels, overstrand first, and the final permutation."""
    ports = [1, 2, 3, 4]
    events = []
    for c in word:
        lane = "abc".index(c.lower())
        pair = ports[lane:lane+2]
        events.append(tuple(pair if c.islower() else reversed(pair)))
        ports[lane:lane+2] = reversed(pair)
    return tuple(events), tuple(ports)


def catalogue():
    # Construct the slide rule from choices of distinct over/middle/under strands.
    changes = {}
    for length in (2, 3):
        for letters in product("abcABC", repeat=length):
            word = "".join(letters)
            events, perm = diagram(word)
            if length == 2:
                if events[0] == events[1]:
                    changes[word] = ("pull", "")
                elif len(set(events[0]+events[1])) == 4:
                    changes[word] = ("swap", word[::-1])
            else:
                if len({frozenset(pair) for pair in events}) != 3:
                    continue
                used = {x for pair in events for x in pair}
                if len(used) != 3 or len({x for x, y in events}) == 3:
                    continue
                ports = [1, 2, 3, 4]
                result = ""
                for top, bottom in reversed(events):
                    i, j = ports.index(top), ports.index(bottom)
                    assert abs(i-j) == 1
                    result += ("abc" if i < j else "ABC")[min(i, j)]
                    ports[i], ports[j] = ports[j], ports[i]
                assert tuple(ports) == perm
                changes[word] = ("slide", result)
    return changes


RULES = catalogue()


def reachable_without_add(start):
    reached = {start}
    work = [start]
    while work:
        word = work.pop()
        for i in range(len(word)-1):
            for length in (2, 3):
                part = word[i:i+length]
                if len(part) != length or part not in RULES:
                    continue
                new = word[:i] + RULES[part][1] + word[i+length:]
                if new not in reached:
                    reached.add(new)
                    work.append(new)
    return reached


def shortest_with_one_add(start):
    """BFS distinct operation sequences, including different gaps for an addition."""
    def successors(w, spent):
        for i in range(len(w)+1):
            if not spent:
                for c in "abcABC":
                    yield (w[:i]+c+c.swapcase()+w[i:], True)
            for n in (2, 3):
                part = w[i:i+n]
                if len(part) == n and part in RULES:
                    yield (w[:i]+RULES[part][1]+w[i+n:], spent)

    root = (start, False)
    best = {root: (0, 1)}
    queue = deque([root])
    while queue:
        state = queue.popleft()
        price, count = best[state]
        if not state[0]:
            return price, count
        for target in successors(*state):
            if target not in best:
                best[target] = price+1, count
                queue.append(target)
            elif best[target][0] == price+1:
                best[target] = price+1, count+best[target][1]
    return None


class OneBight(unittest.TestCase):
    def test_all_local_patterns(self):
        self.assertEqual(Counter(x[0] for x in RULES.values()),
                         dict(pull=6, swap=8, slide=24))
        for length in (2, 3):
            for letters in product("abcABC", repeat=length):
                w = "".join(letters)
                for kind in (("pull", "swap") if length == 2 else ("slide",)):
                    if w in RULES and kind == RULES[w][0]:
                        self.assertEqual(game.move(w, kind, 1), RULES[w][1])
                    else:
                        with self.assertRaises(ValueError):
                            game.move(w, kind, 1)

    def test_no_monotone_escape(self):
        for p, q in ((2, 2), (2, -3), (-3, -5), (8, 9)):
            word = game.start(p, q)
            seen = reachable_without_add(word)
            self.assertEqual(len(seen), 16)
            self.assertTrue(all(len(v) == len(word) for v in seen))
            self.assertNotIn("", seen)

    def test_published_example(self):
        word = game.start(printed=True)
        self.assertEqual(word, "BBCabbAcbbCaBBAc")
        self.assertEqual(shortest_with_one_add(game.start()), (22, 29_417_495_708))
        self.assertEqual(game.optimal_counts(), dict(add=1, pull=9, slide=8, swap=4))
        self.assertEqual(game.move(game.start(), "add", 6, "c"), "BBaCbcCbcAbbaCBBcA")
        with self.assertRaises(ValueError):
            game.move("aBa", "slide", 1)
        with self.assertRaises(ValueError):
            game.start(1, 2)

    def check_program(self, p, q, under, printed):
        w = game.start(p, q, under, printed)
        events, perm = diagram(w)
        self.assertEqual(perm, (1, 2, 3, 4))
        inner, outer = {2, 3}, {1, 4}
        labels = "".join("I" if set(x) == inner else "O" for x in events
                         if set(x) in (inner, outer))
        self.assertEqual(labels, ("I"*abs(p) + "O"*abs(q))*2)
        peak = len(w)
        usage = Counter()
        for op, pos, x in game.solve(p, q, under, printed):
            i = pos-1
            after = game.move(w, op, pos, x)
            if op == "add":
                self.assertEqual(RULES[after[i:i+2]], ("pull", ""))
                self.assertEqual(after[:i]+after[i+2:], w)
            else:
                length = 3 if op == "slide" else 2
                kind, target = RULES[w[i:i+length]]
                self.assertEqual(op, kind)
                self.assertEqual(after, w[:i]+target+w[i+length:])
            w = after
            peak = max(peak, len(w))
            usage[op] += 1
        self.assertEqual(w, "")
        self.assertEqual(peak, len(events)+2)
        self.assertEqual(usage, game.optimal_counts(p, q))

    def test_signed_family(self):
        values = [i for i in range(-8, 9) if abs(i) >= 2]
        for p, q in product(values, repeat=2):
            for under, printed in product((False, True), repeat=2):
                self.check_program(p, q, under, printed)
        self.check_program(40, 40, False, True)


if __name__ == "__main__":
    unittest.main()

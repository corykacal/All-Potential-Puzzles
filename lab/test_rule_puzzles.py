"""Second solver for lab/rule_puzzles.py. It reads the rules from their letters and walks
over tuples. It shares no solving code with the program."""
import itertools
import sys
import unittest
from collections import deque
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import rule_puzzles as rp


def legal(setting, text):
    """No word of the text describes the setting. Small: in. Capital: out."""
    return not any(all(setting[ord(c.lower()) - 97] == c.isupper() for c in word)
                   for word in text.split())


def distances(start, text):
    """Shortest number of slides from a setting to every setting that can be reached."""
    far, line = {start: 0}, deque([start])
    while line:
        x = line.popleft()
        for i in range(len(x)):
            y = x[:i] + (not x[i],) + x[i + 1:]
            if y not in far and legal(y, text):
                far[y] = far[x] + 1
                line.append(y)
    return far


def longest(N, text):
    """The largest distance between two settings that can be reached from each other."""
    return max((max(distances(x, text).values())
                for x in itertools.product((False, True), repeat=N) if legal(x, text)), default=0)


class RulePuzzles(unittest.TestCase):
    def test_stored_lists(self):
        for N, row in rp.LONGEST.items():
            for M, (length, text) in enumerate(row, 1):
                with self.subTest(N=N, M=M):
                    self.assertLessEqual(len(text.split()), M)
                    self.assertTrue(all(2 <= len(w) <= 3 for w in text.split()))
                    self.assertEqual(longest(N, text), length)
                    self.assertEqual(max(distances((False,) * N, text).values()), length)

    def test_small_tables_by_trying_every_list(self):
        for N, M in ((3, 1), (3, 2), (3, 3), (4, 1), (4, 2)):
            words = [rp.write([r]) for r in rp.all_rules(N)]
            best = max(longest(N, " ".join(w)) for w in itertools.combinations(words, M))
            row = rp.LONGEST[N]
            self.assertEqual(best, row[min(M, len(row)) - 1][0])

    def test_search_agrees(self):
        for N, M in ((3, 4), (4, 3), (4, 5), (5, 4)):
            length, rules = rp.longest(N, M, N - 1)
            row = rp.LONGEST[N]
            self.assertEqual(length, row[min(M, len(row)) - 1][0])
            self.assertEqual(longest(N, rp.write(rules)), length)

    def test_measures(self):
        text, goal = "Ab ACd aBe cDE bcE Cde aBD", (True,) * 5
        far = distances((False,) * 5, text)
        m = rp.measure(rp.read(text), 5, "ABCDE")
        self.assertEqual((m["moves"], m["settings"], m["ways"]), (far[goal], len(far), 1))
        x = (False,) * 5
        for c in m["solution"]:
            i = ord(c) - 97
            x = x[:i] + (not x[i],) + x[i + 1:]
            self.assertTrue(legal(x, text))
        self.assertEqual(x, goal)

    def test_a_dropped_rule_is_noticed(self):
        text = rp.LONGEST[5][4][1]
        for k in range(5):
            less = " ".join(w for j, w in enumerate(text.split()) if j != k)
            self.assertLess(longest(5, less), 10)


if __name__ == "__main__":
    unittest.main()

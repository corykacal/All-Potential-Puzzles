"""Independent enumeration and replay for the flip model."""
import unittest
from collections import Counter
from itertools import permutations, product

if __package__:
    from .flip_colors import Machine, compile_ball, global_cover, home, through
else:
    from flip_colors import Machine, compile_ball, global_cover, home, through


def reduced_words(letters, h):
    return [''.join(w) for n in range(h+1) for w in product(letters, repeat=n)
            if all(a != b for a, b in zip(w, w[1:]))]


def reduced(word):
    stack = []
    for a in word:
        if stack and a == stack[-1]:
            stack.pop()
        else:
            stack.append(a)
    return ''.join(stack)


def enumerate_minima(letters, words):
    # Any smaller machine embeds in this many slots by fixing the unused ones.
    # Only root and neighbors have prescribed slot names, in discovery order.
    size = len(words)
    flips = [[] for _ in range(size)]
    for p in permutations(range(size)):
        if all(p[p[q]] == q for q in range(size)):
            flips[p[0]].append(p)
    paths = [(words.index(w[:-1]), letters.index(w[-1])) for w in words[1:]]
    histories = set()
    for images in product(range(len(letters)+1), repeat=len(letters)):
        if any(v > 1+max((0,)+images[:i]) for i, v in enumerate(images)):
            continue
        choices = [flips[j] for j in images]
        if len(words[-1]) == 2:
            # At radius two only destinations from root and neighbors matter.
            choices = [{row[:max(images)+1] for row in rows} for rows in choices]
        for rows in product(*choices):
            slots = [0]
            for p, a in paths:
                slots.append(rows[a][slots[p]])
            names = {}
            histories.add(tuple(names.setdefault(q, len(names)) for q in slots))
    minima = {}
    for history in histories:
        for colors in product((0, 1), repeat=max(history)+1):
            observed = tuple(colors[q] for q in history)
            old = minima.get(observed, (size, size))
            minima[observed] = tuple(min(old[c], colors.count(c)) for c in (0, 1))
    return minima


def cyclic_rule(k):
    # State 0 is empty. Otherwise store (last letter, current bit).
    rows = {i: tuple(1+2*i+int(q > 0 and ((q-1)//2+1) % k == i)
                     for q in range(2*k+1)) for i in range(k)}
    return Machine((0,)+(0, 1)*k, rows)


def ball(k, r):
    return 1+k*sum((k-1)**j for j in range(r))


class FlipTests(unittest.TestCase):
    def check_flips(self, device):
        for row in device.rows.values():
            self.assertEqual(tuple(row[q] for q in row), tuple(range(len(row))))

    def test_every_binary_table(self):
        cases = [('ab', 3, [2, 6, 18, 40, 32, 30]),
                 ('abc', 2, [2, 14, 96, 302, 368, 218, 24])]
        for letters, h, histogram in cases:
            words = reduced_words(letters, h)
            minima = enumerate_minima(letters, words)
            self.assertEqual(len(minima), 2**len(words))
            self.assertEqual(Counter(map(sum, minima.values())),
                             dict(enumerate(histogram, 1)))
            for observed, counts in minima.items():
                device = compile_ball(letters, dict(zip(words, observed)))
                self.check_flips(device)
                self.assertEqual(tuple(map(device.read, words)), observed)
                self.assertEqual(tuple(device.colors.count(c) for c in (0, 1)), counts)

    def test_ordered_pairs(self):
        # The a-images from b, c, d follow a 3-cycle of colors.
        values = (0, 1, 2, 3, 4, 1, 1, 1, 3, 2, 2, 4, 3, 3, 2, 4, 4)
        table = dict(zip(reduced_words('abcd', 2), values))
        device = compile_ball('abcd', table)
        self.check_flips(device)
        self.assertEqual(Counter(device.colors), Counter({0: 1, 1: 1, 2: 2, 3: 2, 4: 2}))
        for n in range(3):
            for w in product('abcd', repeat=n):
                self.assertEqual(device.read(w), table[reduced(w)])

    def test_two_rays(self):
        # Independent test on a line. Each two-step transition enters a cycle
        # within three iterations and then has period dividing lcm(1,2,3).
        # Thus a 12-shift check across the origin suffices for global periodicity.
        for a, b in product(product(range(3), repeat=3), repeat=2):
            for green in range(3):
                rule = Machine(tuple(q == green for q in range(3)), {'a': a, 'b': b})
                line = {q: rule.read((('ab' if q > 0 else 'ba')*15)[:abs(q)])
                        for q in range(-30, 31)}
                periodic = all(line[q] == line[q+12] for q in range(-30, 19))
                device = global_cover(rule)
                self.assertEqual(periodic, device is not None)
                if periodic:
                    self.check_flips(device)
                    self.assertLessEqual(len(device.colors), 12)
                    for q, output in line.items():
                        w = (('ab' if q > 0 else 'ba')*15)[:abs(q)]
                        self.assertEqual(device.read(w), output)
                    self.assertEqual(len(device.colors),
                                     len(through(rule, 2*len(device.colors)-2).colors))

    def test_exact(self):
        rule = Machine(('A', 'B', 'A', 'C'), {'a': (1, 0, 3, 2),
                      'b': (0, 2, 1, 3), 'c': (3, 2, 1, 0)}, 3)
        device = global_cover(rule)
        self.check_flips(device)
        self.assertEqual(len(device.colors), 4)
        for w in reduced_words('abc', 6):
            self.assertEqual(rule.read(w), device.read(w))

    def test_growth_laws(self):
        for k in (2, 3, 4):
            singleton = home(range(k))
            high = cyclic_rule(k)
            self.assertIsNone(global_cover(singleton))
            if k >= 3:
                self.assertIsNone(global_cover(high))
            for h in range(8):
                device = through(singleton, h)
                self.check_flips(device)
                r, odd = divmod(h, 2)
                self.assertEqual(len(device.colors), ball(k, r)+odd*(k-1)**r)
                self.assertEqual(device.colors.count('green'), 1)
                if h and k >= 3:
                    self.assertGreaterEqual(len(through(high, h).colors), ball(k, h-1))

    def test_return(self):
        device = through(home('abc'), 3)
        self.assertEqual(device.read('abca'), 'green')
        for n in range(4):
            for w in product('abc', repeat=n):
                self.assertEqual(device.read(w), 'red' if reduced(w) else 'green')

    def test_boundaries(self):
        for alphabet in ('', 'a'):
            machine = home(alphabet)
            self.assertEqual(global_cover(machine), through(machine, 100))
            self.assertEqual(len(global_cover(machine).colors), len(alphabet)+1)
        for bad in (-1, 1.5, True):
            with self.assertRaises(ValueError):
                through(home('ab'), bad)
        for alphabet, table in [('a', {}), ('a', {'': 0, 'aa': 1}), ('a', {'': 1, 'b': 2}),
                                ('ab', {'': 0, 'a': 1}), ('aa', {'': 0})]:
            with self.assertRaises(ValueError):
                compile_ball(alphabet, table)


if __name__ == '__main__':
    unittest.main()

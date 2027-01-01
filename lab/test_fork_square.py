"""The joint choices and the full signed-word diagrams give different answers."""
from itertools import product
import unittest

if __package__:
    from .fork_square import generate, collapse, PATTERNS
    from .fork_gap import mappings
    from .filtration import compile_board, parse
else:
    from fork_square import generate, collapse, PATTERNS
    from fork_gap import mappings
    from filtration import compile_board, parse


def apply_words(images, word):
    """Substitute free group words and cancel adjacent inverses."""
    out = []
    for letter in word:
        image = images[abs(letter)-1]
        for value in (image if letter > 0 else [-v for v in reversed(image)]):
            if out and out[-1] == -value:
                out.pop()
            else:
                out.append(value)
    return out


def game(missing, request):
    grades, extra, data = generate(missing, request)
    names = {g: s for s, g in grades.items()}
    _, maps = parse(data)
    old = mappings()
    return {(names[g], names[h]): [[i+1] for i in mapping]
            for (g, h), mapping in maps.items()
            if (collapse(names[g]), collapse(names[h])) in old}


class SquareTest(unittest.TestCase):
    def test_all_readers(self):
        for missing, request in product(PATTERNS, repeat=2):
            grades, _, data = generate(missing, request)
            self.assertEqual(len(grades), 13)
            self.assertEqual(len(compile_board(data)['controls']), 45)
            m = game(missing, request)
            self.assertEqual(len(m), 35)

            def pairs(s):
                return {tuple(x) for x in zip(*(map(tuple, m[s, t]) for t in ('T0', 'T1')))}

            matches = pairs('lT') & pairs('rT')
            self.assertEqual(len(matches), int(request != missing))
            self.assertEqual(len(grades['l']), 3 if not matches else 2)
            self.assertEqual(len(data['arrows']), 22 if not matches else 34)
            for t, (a, b) in [('D', ('lD', 'xD')), ('E', ('xE', 'rE'))]:
                self.assertFalse(set(map(tuple, m[a, t])) & set(map(tuple, m[b, t])))

    def test_natural_word_isomorphism(self):
        easy, hard = game('00', '11'), game('11', '11')
        self.assertEqual(easy.keys(), hard.keys())
        # Private outcomes occupy the first two slots on the left.
        f = {s: easy[s, s] for s, t in easy if s == t}
        g = f.copy()
        f['lT'] = [[1], [2], [4], [5], [5, -3, 4]]
        g['lT'] = [[1], [2], [3, -5, 4], [3], [4]]
        for a, b, u, v in [(easy, hard, f, g), (hard, easy, g, f)]:
            for (s, t), arrow in a.items():
                for i, image in enumerate(arrow):
                    word = u[s][i]
                    self.assertEqual(sum(1 if x > 0 else -1 for x in word), 1)
                    self.assertEqual(apply_words(v[s], word), [i+1])
                    self.assertEqual(apply_words(u[t], image), apply_words(b[s, t], word))


if __name__ == '__main__':
    unittest.main()

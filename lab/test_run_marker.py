"""Compare compiled V words with independent finite automata."""
import unittest
from itertools import product

if __package__:
    from . import fixed_v as v
    from .run_marker import compile_dfa
else:
    import fixed_v as v
    from run_marker import compile_dfa


class RunMarker(unittest.TestCase):
    def test_all_two_state_commands(self):
        vectors = tuple(product(range(2), repeat=2))
        for a, b in product(vectors, repeat=2):
            moves = {'a': a, 'b': b}
            machine = compile_dfa(2, moves, 0, [1])
            for length in range(4):
                for w in product(moves, repeat=length):
                    q = 0
                    for x in w:
                        q = moves[x][q]
                    test = machine.probe(iter(w))
                    self.assertEqual(v.table(test) == (('', ''),), q == 1)
                    self.assertEqual(v.table(test*2), (('', ''),))

    def test_history(self):
        f = {'r': (0, 0, 0, 0, 0), 'm': (0, 0, 0, 3, 3), 'p': (1, 2, 3, 4, 0)}
        machine = compile_dfa(5, f, 4, [1, 2])
        self.assertEqual([max(map(len, machine.tags[x])) for x in f], [3, 2, 0])
        state, history = 4, ''
        word = 'pmrppm'
        for x in word:
            history = machine.tags[x][state]+history
            state = f[x][state]
        expected = set()
        for cell in (machine.active, machine.spare):
            addr = cell[state]+history
            expected.update([(addr+'0', addr+'1'), (addr+'1', addr+'0')])
        moved = {(a, b) for a, b in v.table(machine.probe(word)) if a != b}
        self.assertEqual(moved, expected)

    def test_physical_loop_and_cut(self):
        panel = v.apparatus()
        kit = panel.kits[()]
        machine = compile_dfa(4, {'a': (1, 2, 3, 3)}, 0, [0, 1, 2])
        for n in range(5):
            w = machine.probe('a'*n)
            self.assertEqual(v.contracts(panel, (), w), n <= 2)
            route = kit.loop(w)
            self.assertEqual(route[0], route[-1])
            self.assertEqual(len(route), 4*len(w)+1)
            for i, j in set(zip(route, route[1:])):
                self.assertTrue(i in kit.ends.get(j, ()) or j in kit.ends.get(i, ()))

    def test_endpoints(self):
        for accept in ([], [0]):
            m = compile_dfa(1, {}, 0, accept)
            self.assertEqual(v.table(m.probe('')) == (('', ''),), bool(accept))
            with self.assertRaises(KeyError):
                m.probe('x')
        for row in [(), (0, 0), (-1,), (1,), (False,)]:
            with self.assertRaises(ValueError):
                compile_dfa(1, {'a': row}, 0, [])


if __name__ == '__main__':
    unittest.main()

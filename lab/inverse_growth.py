"""Set the exact number of winning words on one fixed graph of openings.

python -B lab/inverse_growth.py 4 11
python -B lab/inverse_growth.py 4 11 --rank 3
python -B lab/inverse_growth.py 4 11 --show recipe
python -B lab/inverse_growth.py 4 11 --show tilt --rank 3
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import json


class Board:
    def __init__(self, steps):
        if type(steps) is not int or steps < 2 or steps % 2:
            raise ValueError('Use a positive even number of switches.')
        self.steps = steps
        self.core = 4*(steps+1)
        self.size = self.core+11
        self.n = 4*steps*self.size
        self.neighbors = [set() for _ in range(self.n)]
        for i in range(steps):
            for bank in 'PQ':
                for copy in range(2):
                    self._cell(i, bank, copy)

    def vertex(self, i, bank, copy, local=0):
        return ((i*2+'PQ'.index(bank))*2+copy)*self.size+local

    def decode(self, v):
        cell, local = divmod(v, self.size)
        return cell//4, 'PQ'[(cell//2) % 2], cell % 2, local

    def _cell(self, i, bank, copy):
        start = self.vertex(i, bank, copy)

        def edge(a, b):
            self.neighbors[start+a].add(start+b)
            self.neighbors[start+b].add(start+a)

        # Width four. Double the number of forward paths for i+1 steps.
        forward = [2]*(i+1)+[1]*(self.steps-i-1)+[0]
        for h, degree in enumerate(forward):
            r = 4*h
            for j in range(4):
                if degree:
                    edge(r+j, r+4+j)
                if degree == 2:
                    edge(r+j, r+4+(j ^ 1))
            # Finish the degree within each layer. Reserve the edge 2--3 for the tag.
            need = 4-degree-(forward[h-1] if h else 0)
            cycle = [(0, 1), (1, 2), (2, 3), (0, 3)]
            for a, b in [[], cycle[::2], cycle, cycle+[(0, 2), (1, 3)]][need]:
                if (r+a, r+b) != (2, 3):
                    edge(r+a, r+b)

        # Two terminals, three connectors, six hidden vertices.
        c = self.core
        for j in range(2):
            edge(2+j, c+j)
            for k in range(3):
                edge(c+j, c+2+k)
                edge(c+2+k, c+5+3*j+k)
        p = c+5
        for j in range(3):
            if bank == 'P':
                edge(p+j, p+(j+1) % 3)
                edge(p+3+j, p+3+(j+1) % 3)
                edge(p+j, p+3+j)
            else:
                for k in range(3):
                    edge(p+j, p+3+k)

    def home(self, target, probe=False):
        if type(target) is not int or not 0 <= target < 1 << self.steps:
            raise ValueError('The target must fit in the selected number of bits.')
        marks = set()
        for i in range(self.steps):
            bit = (target >> i) & 1
            for bank in ('P' if probe else 'PQ'):
                marks.add(self.vertex(i, bank, 0))
                copy = 1-bit if bank == 'P' else bit
                marks.add(self.vertex(i, bank, copy, 4*self.steps))
        return marks

    def openings(self):
        """One private handle per opening, then one shared handle per short edge."""
        contacts = [[v] for v in range(self.n)]
        label = self.n
        for v, row in enumerate(self.neighbors):
            for w in sorted(row):
                if w > v:
                    contacts[v].append(label)
                    contacts[w].append(label)
                    label += 1
        return contacts

    def budget(self, probe=False):
        return 9+(13 if probe else 17)*self.steps

    def unrank(self, target, rank):
        self.home(target)
        if type(rank) is not int or not 0 <= rank < target:
            raise ValueError('No winning word at this rank.')
        for i in range(self.steps):
            if (target >> i) & 1:
                if rank < 1 << i:
                    return i, rank
                rank -= 1 << i
        raise AssertionError('Invalid decomposition')

    def solve(self, target, rank=0):
        """Unrank by active bit and then by early lane choices, starting at zero."""
        i, rest = self.unrank(target, rank)
        s = self.vertex(i, 'P', 0)
        return [s]+[s+4*h+((rest >> (i-h)) & 1 if h <= i else 0)
                    for h in range(1, self.steps+1)]

    def tilt_word(self, target, rank=0):
        i, rest = self.unrank(target, rank)
        return format((1 << i)+rest, f'0{self.steps}b')

    def tilt(self, target):
        """A fixed pair of permutations, with one of two goal pads for each bit."""
        self.home(target)
        t = self.steps

        def pad(level, first=0):
            return level*(level+1)//2+first

        def late(first):
            return pad(t+1)+first-1

        def function(bit):
            out = []
            for j in range(t):
                for first in range(j+1):
                    out.append(pad(j+1, first if first or not bit else j+1))
            out.append(0)  # terminal with no one-bit
            out.extend(late(first) for first in range(1, t+1))
            # Complete the permutation at the late pads with the omitted images.
            out.extend(pad(j, 0 if bit else j) for j in range(1, t+1))
            return tuple(out)

        goals = [pad(t, t-i) if (target >> i) & 1 else late(t-i) for i in range(t)]
        return (function(0), function(1)), goals

    def births(self, marks, limit):
        """Count all reduced odd words by price, using the full graph and no bit logic."""
        m = len(marks)
        pending = {m+6: [int(v in marks) for v in range(self.n)],
                   m+8: [int(v not in marks) for v in range(self.n)]}
        result = Counter()
        for cost in range(m+6, limit-m-2):
            state = pending.pop(cost, None)
            if state is None:
                continue
            total = sum(state)
            if (cost-m-6) % 2 == 0:  # every switch charge is odd
                end = sum(state[v] for v in marks)
                if end:
                    result[cost+m+3] += end
                if total > end and cost+m+5 <= limit:
                    result[cost+m+5] += total-end
            if cost+9+m+3 > limit:
                continue
            short = pending.setdefault(cost+9, [0]*self.n)
            long = pending.setdefault(cost+11, [0]*self.n)
            for v, row in enumerate(self.neighbors):
                near = sum(state[w] for w in row)
                short[v] += near
                long[v] += total-state[v]-near
        return result


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('steps', type=int)
    cli.add_argument('target', type=int)
    cli.add_argument('--rank', type=int, help='zero-based winning route index')
    cli.add_argument('--show', choices=['summary', 'recipe', 'counts', 'tilt'], default='summary')
    args = cli.parse_args()
    try:
        board = Board(args.steps)
        home = board.home(args.target)
        probe = board.home(args.target, probe=True)
        result = dict(steps=args.steps, target=args.target, openings=board.n, handles=3*board.n,
                      budget=board.budget(), probe_budget=board.budget(True),
                      uniform_short_success=str(Fraction(args.target, args.steps*4**args.steps)))
        if args.rank is not None or (args.target and args.show == 'summary'):
            result['word'] = board.solve(args.target, args.rank or 0)
        if args.show == 'recipe':
            result.update(rail_price=1, handle_price=1, active_handles=board.openings(),
                          home=sorted(home), probe_home=sorted(probe),
                          starts=sorted(v for v in probe if board.decode(v)[-1] == 0),
                          finishes=sorted(v for v in probe if board.decode(v)[-1] == 4*args.steps))
        elif args.show == 'tilt':
            if __package__:
                from .tilt_router import MACROS, binary_router
            else:
                from tilt_router import MACROS, binary_router
            pair, goals = board.tilt(args.target)
            maze = binary_router(*pair)
            result = dict(start=0, goal_pads=goals, permutations=pair,
                          pads=maze.pads, open_cells=len(maze.cells),
                          tilt_budget=8*args.steps, winning_words=args.target)
            if args.rank is not None:
                bits = board.tilt_word(args.target, args.rank)
                result.update(bits=bits, commands=''.join(MACROS[int(x)] for x in bits))
        elif args.show == 'counts':
            limit = board.budget(True)
            a = board.births(board.home(0, probe=True), limit)
            b = board.births(probe, limit)
            result.update(control_births=dict(a), probe_births=dict(b),
                          new_at_threshold=b[limit]-a[limit])
        print(json.dumps(result, indent=2))
    except ValueError as exc:
        cli.error(str(exc))


if __name__ == '__main__':
    main()

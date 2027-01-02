"""The eventual price of a blind tilt board, with a proof that it is final.

    python -B lab/round_price.py                     three worked boards
    python -B lab/round_price.py --board "oo./.o. .../.oG"
    python -B lab/round_price.py --cells "0,0,0 1,0,0 1,0,1"

A board is a finite set of cells. Each call slides the bead to the end of its
run. The goal is the cell with the largest coordinates, and every other cell
can move in some forward direction. A keeper may drop up to k calls. L(k) is
the least length of a script that still gathers every start at the goal.

L(k) = d*k + C for all large k. The program finds C, the first budget J from
which the formula holds, and a script that proves both. See
research/tilt/round_price.md and proofs/RoundPrice.lean.
"""
import argparse
from itertools import permutations

INF = float('inf')
NAMES = 'XYZUVW'


class Board:
    """Forward calls are X, Y, Z and so on. Lower case letters go backwards."""

    def __init__(self, cells):
        self.cells = sorted(set(map(tuple, cells)))
        self.d = d = len(self.cells[0])
        self.names = NAMES[:d] + NAMES[:d].lower()
        at = {p: i for i, p in enumerate(self.cells)}
        top = tuple(max(p[j] for p in self.cells) for j in range(d))
        if top not in at:
            raise ValueError('no cell has the largest coordinate on every axis')
        self.goal = at[top]
        for j in range(d):
            if all(p[j] == top[j] for p in self.cells):
                raise ValueError('an axis never varies')
        self.move = []
        for c in range(2*d):
            row = []
            for p in self.cells:
                while True:
                    q = p[:c % d] + (p[c % d] + (1 if c < d else -1),) + p[c % d+1:]
                    if q not in at:
                        break
                    p = q
                row.append(at[p])
            self.move.append(tuple(row))
        n = range(len(self.cells))
        # short[a] lists the cells which still need the forward call a
        self.short = [[i for i in n if self.cells[i][a] < top[a]] for a in range(d)]
        for i in n:
            if i != self.goal and all(self.move[a][i] == i for a in range(d)):
                raise ValueError('second sink at %s' % (self.cells[i],))

    def longest(self):
        """The largest number R of useful forward calls in a row."""
        best = {}
        for i in sorted(range(len(self.cells)), key=lambda i: -sum(self.cells[i])):
            best[i] = max([1+best[self.move[a][i]] for a in range(self.d)
                           if self.move[a][i] != i], default=0)
        return max(best.values())

    def hear(self, e, c, cap=INF, floor=INF):
        """e[i] is the least number of losses that leaves the bead in cell i.

        Values from cap on count as infinite, finite values are cut at floor."""
        row = self.move[c]
        out = [INF]*len(e)
        for i, v in enumerate(e):
            j = row[i]
            if v < out[j]:
                out[j] = v
            if j != i and v+1 < cap:
                w = v+1 if v+1 < floor else floor
                if w < out[i]:
                    out[i] = w
        return tuple(out)

    def low(self, e):
        """For each axis the least number of losses that leaves the bead short."""
        return tuple(min(e[i] for i in s) for s in self.short)

    def losses(self, script, cap=INF):
        e = (0,)*len(self.cells)
        for c in script:
            e = self.hear(e, self.names.index(c), cap)
        return e

    def survives(self, k, script):
        e = self.losses(script, k+1)
        return all(v > k for i, v in enumerate(e) if i != self.goal)


def explore(start, steps, done, limit=INF):
    """Least waste first. steps(state) yields (waste, label, next state).

    Every state carries the row low(e). A state is dropped when another one
    with the same row, no more waste and larger or equal entries was seen."""
    levels = {0: [(start, None)]}
    cost = {start[1]: 0}
    front = {}
    w = 0
    while levels and w <= limit:
        for node in levels.get(w, ()):
            (key, e), _ = node
            if cost[e] < w:
                continue
            if done(key):
                word = []
                while node[1]:
                    word.append(node[1][1])
                    node = node[1][0]
                return w, word[::-1]
            seen = front.setdefault(key, [])
            if any(all(a >= b for a, b in zip(f, e)) for f in seen):
                continue
            seen.append(e)
            for more, label, (key2, f) in steps(key, e):
                if cost.get(f, INF) > w+more:
                    cost[f] = w+more
                    levels.setdefault(w+more, []).append(((key2, f), (node, label)))
        levels.pop(w, None)
        w += 1
    return None


def least(board, k, limit=INF):
    """(L(k), script), or None when L(k) > d*(k+1)+limit."""
    d, cap = board.d, k+1

    def steps(key, e):
        base = sum(min(v, cap) for v in key)
        for c in range(2*d):
            f = board.hear(e, c, cap)
            low = board.low(f)
            yield 1+base-sum(min(v, cap) for v in low), board.names[c], (low, f)
    zero = (0,)*len(board.cells)
    got = explore((board.low(zero), zero), steps, lambda key: min(key) == INF, limit)
    return got and (d*cap+got[0], ''.join(got[1]))


def rounds_of(d):
    """Every nonempty list of different forward calls, up to rotation."""
    return [r for n in range(1, d+1) for r in permutations(range(d), n) if r[0] == min(r)]


def route(board, limit=INF):
    """Cheapest script with repeated rounds that works for every budget.

    Returns the waste and a list of calls and rounds. A round may be repeated
    for ever once a further copy makes every cell it serves dearer."""
    d, R = board.d, board.longest()
    floor, loops = R+3, rounds_of(d)

    def steps(key, e):
        for c in range(2*d):
            if c < d and key[c] == INF:
                continue
            f = board.hear(e, c, floor=floor)
            low = board.low(f)
            if any(a == INF > b for a, b in zip(key, low)):
                continue
            yield (1+sum(a-b for a, b in zip(key, low) if a < INF), board.names[c], (low, f))
        for loop in loops:
            if any(key[a] == INF for a in loop):
                continue
            served = {i for a in loop for i in board.short[a]}
            f, low = e, key
            for _ in range(R+2):
                old = f
                for a in loop:
                    f = board.hear(f, a)
                    new = board.low(f)
                    if new[a] == low[a]:
                        break
                    low = new
                else:
                    if all(f[i] >= v+(i in served) for i, v in enumerate(old)):
                        g = tuple(INF if i in served else min(v, floor)
                                  for i, v in enumerate(f))
                        yield 0, loop, (board.low(g), g)
                        break
                    continue
                break
    zero = (0,)*len(board.cells)
    return explore((board.low(zero), zero), steps, lambda key: min(key) == INF, limit)


def write_out(board, plan, K):
    """The script of a route at budget K, as (opening, stages).

    A stage is [round, copies, calls after it]. A call is left out as soon as
    its axis is settled, so the copies stop at the first such call."""
    d, cap = board.d, K+1
    e = (0,)*len(board.cells)
    opening, stages = '', []
    for item in plan:
        if isinstance(item, str):
            if board.names.index(item) < d and board.low(e)[board.names.index(item)] == INF:
                continue
            e = board.hear(e, board.names.index(item), cap)
            if stages:
                stages[-1][2] += item
            else:
                opening += item
            continue
        text, full = '', None
        while any(board.low(e)[a] < INF for a in item):
            for a in item:
                if board.low(e)[a] < INF:
                    e = board.hear(e, a, cap)
                    text += board.names[a]
                elif full is None:
                    full = len(text)//len(item)
        if full is None:
            full = len(text)//len(item)
        stages.append([''.join(board.names[a] for a in item), full, text[full*len(item):]])
    return opening, stages


def spell(opening, stages, more=0):
    return opening + ''.join(r*(n+more)+t for r, n, t in stages)


def checks(board, K, opening, stages):
    """The hypotheses of RoundPrice.certified, tested one by one."""
    d, move = board.d, board.move
    R = board.longest()
    idx = board.names.index
    if sorted(''.join(r for r, _, _ in stages)) != sorted(board.names[:d]):
        return False
    here = set(range(len(board.cells)))
    for r, n, tail in stages:
        calls = [idx(c) for c in r]
        clear = {i for i in range(len(board.cells)) if all(i not in board.short[a] for a in calls)}
        if n < R or any(move[c][i] not in here for c in calls for i in here) or \
           any(move[c][i] not in clear for c in calls for i in clear) or \
           any(all(move[c][i] == i for c in calls) for i in here-clear):
            return False
        here &= clear
        if any(move[idx(c)][i] not in here for c in tail for i in here):
            return False
    return here == {board.goal} and board.survives(K, spell(opening, stages))


def price(board, top=40):
    """Everything about the eventual price, or None if the search gives up."""
    waste, plan = route(board)
    d, C, R = board.d, board.d+waste, board.longest()
    for K in range(R, top):
        opening, stages = write_out(board, plan, K)
        if len(spell(opening, stages)) == d*K+C and checks(board, K, opening, stages):
            break
    else:
        return None
    excess = []
    for k in range(top):
        got = least(board, k, C-d)
        excess.append(got[0]-d*k)
        if excess[-1] == C:
            return dict(C=C, J=k, excess=excess, K=K, opening=opening, stages=stages,
                        R=R, script=got[1])
    return None


def parse(text):
    """Layers from z=0 up, separated by spaces, with rows separated by slashes."""
    return [(x, y, z) for z, layer in enumerate(text.split())
            for y, row in enumerate(layer.split('/'))
            for x, ch in enumerate(row) if ch != '.']


EXAMPLES = {
    'eleven chambers with a retreat': 'o../o../... o../oo./... ooo/.oo/..G',
    'ten cells where one order is not enough': 'oo./.o./... .oo/.oo/... .../..o/.oG',
    'a price that rises twice': 'o.../..../.... oo../.o../.oo. ..../..../..oo ..../..../...G',
}


def show(name, board):
    got = price(board)
    print(name)
    if not got:
        print('  no certificate found')
        return
    d = board.d
    print('  %d cells, %d axes, at most %d useful forward calls in a row'
          % (len(board.cells), d, got['R']))
    print('  L(k) - %d*k for k = 0..%d: %s' % (d, got['J'], ' '.join(map(str, got['excess']))))
    print('  L(k) = %d*k + %d for every k >= %d' % (d, got['C'], got['J']))
    print('  script at budget %d+n: %s' % (got['K'], got['opening'] + ''.join(
        '(%s)^(%d+n)%s' % (r, n, t) for r, n, t in got['stages'])))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--board', help='layers separated by spaces, rows by slashes')
    ap.add_argument('--cells', help='comma separated coordinates')
    opt = ap.parse_args()
    if opt.board:
        show('board', Board(parse(opt.board)))
    elif opt.cells:
        show('board', Board([tuple(map(int, p.split(','))) for p in opt.cells.split()]))
    else:
        for name, text in EXAMPLES.items():
            show(name, Board(parse(text)))


if __name__ == '__main__':
    main()

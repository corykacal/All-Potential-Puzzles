"""Test the fork obstruction and recover both games from their control graphs."""
from itertools import product
import unittest

if __package__:
    from .fork_gap import TOP, BOTTOM, PLANE, cube, states, mappings, instance
    from .filtration import below, compile_board
    from .merge_prices import linear_orders
else:
    from fork_gap import TOP, BOTTOM, PLANE, cube, states, mappings, instance
    from filtration import below, compile_board
    from merge_prices import linear_orders


def prescribed():
    pairs = {(i, t) for t, pair in TOP.items() for i in pair}
    return (pairs | {(s, s) for s in PLANE} | {(i, i+t) for i, t in pairs}
            | {(i+t, t) for i, t in pairs})


def exclusions(old):
    """Single-arrow obstructions derived only from the original maps."""
    for i, j in product(PLANE, repeat=2):
        if (i, j) in old:
            continue
        for k in PLANE:
            if (i, k) in old and (j, k) in old and not set(old[i, k]) <= set(old[j, k]):
                yield i, j
                break
            if (k, i) in old and (k, j) in old:
                if len(set(zip(old[k, i], old[k, j]))) > len(set(old[k, i])):
                    yield i, j
                    break


def sweep():
    """Eliminate every first order with all its potential second orders."""
    old = mappings()
    names = tuple(PLANE)
    idx = names.index
    n = len(names)
    parents = [{idx(i) for i in names if i != j and (i, j) in old} for j in names]
    # Relabel symmetric corners in first-coordinate order.
    parents[idx('x')].add(idx('l'))
    parents[idx('r')].add(idx('x'))
    banned = [(idx(i), idx(j)) for i, j in exclusions(old)]
    compulsory = [sum(1 << idx(j) for j in names if i != j and (i, j) in old)
                  for i in names]
    forks = []
    for t, (a, b) in TOP.items():
        x = next(i for i in BOTTOM if i not in (a, b))
        if states(x) and set(old[a+t, t]).isdisjoint(old[b+t, t]):
            forks.append((idx(x), idx(a+t), idx(b+t)))
    total = viable = 0
    for order in linear_orders(parents):
        total += 1
        rank = list(map(order.index, range(n)))
        reach = compulsory.copy()
        for i, j in banned:
            if rank[i] < rank[j]:
                reach[j] |= 1 << i
        for k in range(n):
            for i in range(n):
                if reach[i] & (1 << k):
                    reach[i] |= reach[k]
        if any(bits & (1 << i) for i, bits in enumerate(reach)):
            continue
        viable += 1
        if not any(rank[x] < min(rank[a], rank[b]) and
                   reach[x] & (1 << a) and reach[x] & (1 << b) for x, a, b in forks):
            raise AssertionError(('No forced disjoint fork', order))
    return total, viable


class ForkGapTest(unittest.TestCase):
    def test_intervals(self):
        p = prescribed()
        q = {(i, j) for i, j in product(PLANE, repeat=2) if below(PLANE[i], PLANE[j])}
        self.assertEqual(len(p), 30)
        self.assertEqual(set(mappings()), p)
        self.assertEqual(q, p | set(product(['x', 'xD', 'xE'], ['T', 'lT', 'rT'])))
        for i, j in p:
            for k in PLANE:
                self.assertEqual((i, k) in q and (k, j) in q, (i, k) in p and (k, j) in p)

    def test_erase(self):
        for (i, j), image in mappings().items():
            for (origin, marker), dest in zip(states(i), image):
                keep = (j, marker) in prescribed()
                self.assertEqual(states(j)[dest], (origin, marker if keep else ''))

    def test_all_components_and_inclusions(self):
        old = mappings()
        for pointed, grades in [(False, cube()), (True, PLANE)]:
            board = compile_board(instance(pointed))
            nodes = board['controls']
            self.assertEqual(len(nodes), 45 if pointed else 33)
            names = {g: x for x, g in grades.items()}
            for t, g in grades.items():
                # Read eligibility from actual prices. Recover components without the maps.
                active = {i for i, v in enumerate(nodes)
                          if all(p <= b+1 for p, b in zip(v['prices'], g))}
                group = {i: i for i in active}
                for i, j in board['allowed_pairs']:
                    if i in active and j in active and group[i] != group[j]:
                        group = {k: group[i] if a == group[j] else a for k, a in group.items()}
                labels = {group[i]: nodes[i]['face'][0] for i in active if nodes[i]['grade'] == g}
                self.assertEqual(set(group.values()), set(labels))
                self.assertEqual(set(labels.values()), set(range(len(states(t))+pointed)))
                for i in active:
                    s, (a,) = names[nodes[i]['grade']], nodes[i]['face']
                    original = old.get((s, t), [])
                    dest = original[a] if a < len(original) else len(states(t))
                    self.assertEqual(labels[group[i]], dest)

    def test_forced_contradiction(self):
        self.assertEqual(sweep(), (42256, 2))


if __name__ == '__main__':
    unittest.main()

"""Crown Relay. Run python -B lab/test_solid_mission.py from the project root."""

from collections import Counter, deque
from itertools import combinations, product
import unittest


# A low, A high, B low, B high, crown blade, empty.
CROWN, EMPTY = 4, 5


def side(piece, seam, outgoing, z):
    """Normal coordinate in units h/16 at an integral tooth extremum z."""
    local = z - piece % 2
    if outgoing:
        local += piece // 2 + seam
    wave = 4 if local % 2 == 0 else -4
    return wave - 1 if outgoing else wave + 1


def packings(n, twists):
    """Build contacts geometrically, then link by single unseatings in either direction."""
    assert len(twists) == n
    blocked = [
        {(a, b) for a, b in product(range(4), repeat=2)
         if any(side(a, seam, True, z) > side(b, seam, False, z) for z in (2, 3))}
        for seam in twists
    ]
    graph = {}
    for row in product(range(6), repeat=n):
        if row.count(CROWN) > 1 or (CROWN in row and (2 in row or 3 in row)):
            continue
        if any((a, row[(i + 1) % n]) in blocked[i] for i, a in enumerate(row)):
            continue
        graph[row] = []
    for row, links in graph.items():
        for i, a in enumerate(row):
            if a != EMPTY:
                reduced = row[:i] + (EMPTY,) + row[i+1:]
                links.append(reduced)
                graph[reduced].append(row)
    return graph


def distances(graph, start, vacancies, contiguous=False):
    queue = deque([start])
    price = {start: 0}
    while queue:
        here = queue.popleft()
        for there in graph[here]:
            if there in price or there.count(EMPTY) > vacancies:
                continue
            if contiguous and sum(a == EMPTY and there[i-1] != EMPTY
                                  for i, a in enumerate(there)) > 1:
                continue
            price[there] = price[here] + 1
            queue.append(there)
    return price


def inventory(row):
    """One bit per piece identity. All orientations of the single crown share one bit."""
    return sum(1 << (2 * len(row) if a == CROWN else 2 * i + a // 2)
               for i, a in enumerate(row) if a != EMPTY)


class CrownRelay(unittest.TestCase):
    def test_observed_inventories(self):
        for n in range(3, 7):
            inventories = []
            for parity in (0, 1):
                graph = packings(n, [0] * (n-1) + [parity])
                counts = Counter(inventory(row) for row in graph)
                self.assertEqual(sum(v for k, v in counts.items() if k.bit_count() == n),
                                 2**n + 2*n)
                self.assertEqual(len(counts), 3**n - 2**(n-1) + 2**n - 1)
                inventories.append(counts)

            a, b = inventories
            self.assertEqual({k: v for k, v in a.items() if k.bit_count() < n},
                             {k: v for k, v in b.items() if k.bit_count() < n})
            self.assertNotEqual(a, b)
            for sample in combinations(range(2*n+1), n-1):
                mask = sum(1 << i for i in sample)
                def histogram(counts):
                    return Counter(k & mask for k, v in counts.items()
                                   if k.bit_count() == n for _ in range(v))
                self.assertEqual(histogram(a), histogram(b))

    def test_every_full_ring(self):
        for n in range(3, 7):
            for parity in (0, 1):
                graph = packings(n, [0] * (n-1) + [parity])
                ordinary = [r for r in graph if CROWN not in r and EMPTY not in r]
                self.assertEqual(len({tuple(a % 2 for a in r) for r in ordinary}), 2**n)
                for start in ordinary:
                    one = distances(graph, start, 1)
                    two = distances(graph, start, 2)
                    three = distances(graph, start, 3)
                    for goal in ordinary:
                        changes = [a % 2 != b % 2 for a, b in zip(start, goal)]
                        runs = sum(changed and not changes[i-1]
                                   for i, changed in enumerate(changes))
                        bound = 2 * (sum(changes) + runs)
                        self.assertEqual(goal in one, goal == start)
                        self.assertEqual(two[goal], bound + 2 * all(changes))
                        self.assertEqual(three[goal], bound)

    def test_crown_transfers_and_return(self):
        for n in range(3, 7):
            for parity in (0, 1):
                graph = packings(n, [0] * (n-1) + [parity])
                crowned = [r for r in graph if CROWN in r and EMPTY not in r]
                self.assertEqual(len(crowned), 2*n)
                successor = {}
                for start in crowned:
                    one = distances(graph, start, 1)
                    two = distances(graph, start, 2)
                    i = start.index(CROWN)
                    for j in range(n):
                        targets = [row for row in crowned if row[j] == CROWN]
                        self.assertEqual(len(targets), 2)
                        if i != j:
                            s = min((i-j) % n, (j-i) % n)
                            self.assertEqual(min(two[row] for row in targets),
                                             2*s + 2 if parity else 4)
                            self.assertEqual(sum(row in one for row in targets), 1-parity)
                        for row in targets:
                            changed = sum(a != b and CROWN not in (a, b)
                                          for a, b in zip(start, row))
                            self.assertEqual(two[row], 4 * (i != j) + 2*changed)
                    options = [row for row in crowned
                               if row[(i+1) % n] == CROWN and two[row] == 4]
                    self.assertEqual(len(options), 1)
                    successor[start] = options[0]
                for start in crowned:
                    here = start
                    for _ in range(n):
                        here = successor[here]
                    self.assertEqual(here, tuple(a if a == CROWN else a ^ parity
                                                  for a in start))

    def test_circular_gap(self):
        for n in range(3, 7):
            for parity in (0, 1):
                graph = packings(n, [0] * (n-1) + [parity])
                for row in graph:
                    if EMPTY in row or CROWN in row:
                        continue
                    target = tuple(a ^ 1 for a in row)
                    # Intermediate limits lie between the two equal endpoints.
                    for budget in {2, n-1, n}:
                        price = distances(graph, row, budget, contiguous=True)
                        self.assertEqual(price[target], 2*n + 2*(budget < n))


if __name__ == "__main__":
    unittest.main()

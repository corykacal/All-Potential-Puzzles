"""Checks beside the Lean proofs about priced boards, stations, meter rows and referees.

Every network on four places is played out. Plays may use a row in both directions, so the
theorems of research/universal/prices.md and research/boards/spine.md meet all ways to break them. The six meter
rows are tried on every set of labels, and the referee puzzles are searched from the start.
"""
from itertools import product
from unittest import TestCase, main

START, FINISH = 0, 3
ARCS = [(u, v) for u in range(3) for v in range(4) if u != v]


# A network is a list of arcs (from, to, weight). A solution is a walk that stops at the finish.

def solutions(arcs, budget):
    found = []

    def walk(at, spent, used):
        if at == FINISH:
            found.append(tuple(used))
            return
        for i, (u, v, w) in enumerate(arcs):
            if u == at and spent+w <= budget:
                walk(v, spent+w, used+[i])
    walk(START, 0, [])
    return found


def plays(rows, first, last, cap):
    """All plays within the cap. A row is (from, to, price) and may be used both ways.
    A move is the row number with True for forward."""
    at_place = {}
    for i, (u, v, c) in enumerate(rows):
        at_place.setdefault(u, []).append((v, c, (i, True)))
        at_place.setdefault(v, []).append((u, c, (i, False)))
    todo = [(first, 0, ())]
    while todo:
        at, spent, used = todo.pop()
        if at == last:
            yield used
            continue
        for to, c, move in at_place.get(at, ()):
            if spent+c <= cap:
                todo.append((to, spent+c, used+(move,)))


def enforces(arcs, prices, cap, wanted):
    """The plays within the cap are the solutions, all forward. Rows without a price are absent."""
    rows = [(u, v, c) for (u, v, _), c in zip(arcs, prices) if c is not None]
    names = [i for i, c in enumerate(prices) if c is not None]
    seen = set()
    for play in plays(rows, START, FINISH, cap):
        if not all(ahead for _, ahead in play):
            return False
        seen.add(tuple(names[i] for i, _ in play))
    return seen == set(wanted)


def heights(arcs, useful):
    """Longest walk along useful arcs that ends at each place, or None if they close a cycle."""
    height = [0]*4
    for _ in range(4):
        for i in useful:
            u, v, _ = arcs[i]
            height[v] = max(height[v], height[u]+1)
    return None if max(height) > 3 else height


def networks(budget, weights):
    """All networks on four places with at least one solution."""
    for mask in range(1, 1 << len(ARCS)):
        arcs = [(u, v, w) for i, ((u, v), w) in enumerate(zip(ARCS, weights)) if mask >> i & 1]
        wanted = solutions(arcs, budget)
        if wanted:
            yield arcs, wanted


CASES = ((3, (1,)*9), (2, (0, 1, 2, 1, 0, 1, 1, 1, 0)))


class Prices(TestCase):
    def test_prices_exist_exactly_without_a_useful_cycle(self):
        counts = []
        for budget, weights in CASES:
            count = [0, 0]
            for arcs, wanted in networks(budget, weights):
                useful = sorted({i for walk in wanted for i in walk})
                height = heights(arcs, useful)
                count[height is None] += 1
                if height is not None:
                    step, prices = budget//2+1, [None]*len(arcs)
                    for i in useful:
                        u, v, w = arcs[i]
                        prices[i] = w+step*(height[v]-height[u])
                    cap = budget+step*(height[FINISH]-height[START])
                    self.assertTrue(all(c is None or c > 0 for c in prices))
                    self.assertTrue(enforces(arcs, prices, cap, wanted))
                    for i in set(range(len(arcs)))-set(useful):
                        prices[i] = cap+1
                    self.assertTrue(enforces(arcs, prices, cap, wanted))
                elif len(useful) <= 7:
                    # A row that no solution uses can only do harm, so it is left out. The least
                    # cap that admits every solution is the best one.
                    for some in product((1, 2, 3), repeat=len(useful)):
                        prices = [None]*len(arcs)
                        for i, c in zip(useful, some):
                            prices[i] = c
                        cap = max(sum(prices[i] for i in walk) for walk in wanted)
                        self.assertFalse(enforces(arcs, prices, cap, wanted))
            counts.append(count)
        self.assertEqual([[267, 117], [236, 140]], counts)


# Stations.

def words(arcs, wanted):
    return {(START,)+tuple(arcs[i][1] for i in walk) for walk in wanted}


def tape_by_words(all_words):
    """Shortest list that contains every word with gaps, from the positions in all words."""
    all_words = sorted(all_words)
    layer = {(0,)*len(all_words): ()}
    seen = set(layer)
    while True:
        for state, tape in layer.items():
            if all(i == len(word) for i, word in zip(state, all_words)):
                return tape
        following = {}
        for state, tape in layer.items():
            for letter in range(4):
                new = tuple(i+(i < len(word) and word[i] == letter) for i, word in zip(state, all_words))
                if new not in seen:
                    seen.add(new)
                    following[new] = tape+(letter,)
        layer = following


def tape_by_places(arcs, budget):
    """The search of spine.md. It keeps one number for each place and never sees a word."""
    far = budget+1
    rest = [far]*3+[0]
    for _ in range(4):
        for u, v, w in arcs:
            rest[u] = min(rest[u], w+rest[v])
    first = tuple(0 if v == START else far for v in range(4))
    layer, seen = {first: ()}, {first}
    while True:
        for state, tape in layer.items():
            if min(state) == far:
                return tape
        following = {}
        for state, tape in layer.items():
            for letter in range(4):
                new = list(state)
                new[letter] = far
                for u, v, w in arcs:
                    if u == letter and state[u]+w+rest[v] <= budget:
                        new[v] = min(new[v], state[u]+w)
                new = tuple(new)
                if new not in seen:
                    seen.add(new)
                    following[new] = tape+(letter,)
        layer = following


def board(arcs, tape, budget):
    """One station for each letter. An arc leads to the next copy of its end."""
    step, rows, names = budget//2+1, [], []
    for i, letter in enumerate(tape):
        for name, (u, v, w) in enumerate(arcs):
            if u == letter and v in tape[i+1:]:
                j = tape.index(v, i+1)
                rows.append((i, j, w+step*(j-i)))
                names.append(name)
    return rows, names, budget+step*(len(tape)-1)


class Stations(TestCase):
    def test_shortest_tape_gives_an_exact_board(self):
        sizes = []
        for budget, weights in CASES:
            size = {}
            for arcs, wanted in networks(budget, weights):
                tape = tape_by_words(words(arcs, wanted))
                self.assertEqual(len(tape), len(tape_by_places(arcs, budget)))
                useful = {i for walk in wanted for i in walk}
                places = {v for word in words(arcs, wanted) for v in word}
                # Every place needs a station. One each is enough just when no useful cycle exists.
                self.assertEqual(len(tape) == len(places), heights(arcs, useful) is not None)
                rows, names, cap = board(arcs, tape, budget)
                seen = []
                for play in plays(rows, 0, len(tape)-1, cap):
                    self.assertTrue(all(ahead for _, ahead in play))
                    seen.append(tuple(names[i] for i, _ in play))
                self.assertEqual(len(seen), len(set(seen)))
                self.assertEqual(sorted(wanted), sorted(seen))
                size[len(tape)] = size.get(len(tape), 0)+1
            sizes.append(size)
        self.assertEqual([{2: 92, 3: 92, 4: 143, 5: 54, 6: 3},
                          {2: 136, 3: 84, 4: 16, 5: 56, 6: 28, 8: 16, 10: 40}], sizes)

    def test_two_orders(self):
        arcs = [(0, 1, 1), (0, 2, 1), (1, 2, 1), (2, 1, 1), (1, 3, 1), (2, 3, 1)]
        wanted = solutions(arcs, 3)
        self.assertEqual({(0, 1, 3), (0, 2, 3), (0, 1, 2, 3), (0, 2, 1, 3)}, words(arcs, wanted))
        self.assertEqual(5, len(tape_by_words(words(arcs, wanted))))
        for letters in product(range(4), repeat=4):
            steps = [iter(letters) for _ in wanted]
            self.assertFalse(all(all(v in at for v in word) for at, word in zip(steps, words(arcs, wanted))))


# Meter rows. Labels are ('s', i), shared by all copies, and (h, i), private to copy h.

def faces(copies):
    """Ten triangles in every copy. Indices count modulo three."""
    out = {frozenset(('s', i) for i in range(3))}
    for h, i in product(range(copies), range(3)):
        j, k = (i+1) % 3, (i+2) % 3
        out |= {frozenset((('s', i), ('s', j), (h, k))), frozenset((('s', i), (h, i), (h, j))),
                frozenset((('s', i), (h, i), (h, k)))}
    return out


def meter(copies):
    """Six rows (charges, cap)."""
    rows = []
    for i in range(3):
        charge = {('s', j): 1+(i == j) for j in range(3)}
        charge |= {(h, j): 2*(i == j) for h in range(copies) for j in range(3)}
        rows.append((charge, 4))
    for i in range(3):
        j, k = (i+1) % 3, (i+2) % 3
        charge = {('s', i): 0, ('s', j): 1, ('s', k): 0}
        for h in range(copies):
            charge |= {(h, i): 4*copies-2*h-2, (h, j): 2*h+1, (h, k): 2*h+2}
        rows.append((charge, 4*copies))
    return rows


class Rows(TestCase):
    def test_six_rows_on_every_set_of_labels(self):
        counts = []
        for copies in (1, 2, 3):
            labels = [('s', i) for i in range(3)]+[(h, i) for h in range(copies) for i in range(3)]
            legal, rows = faces(copies), meter(copies)
            self.assertEqual(9*copies+1, len(legal))
            count = 0
            for mask in range(1 << len(labels)):
                chosen = frozenset(x for i, x in enumerate(labels) if mask >> i & 1)
                passes = all(sum(charge[x] for x in chosen) <= cap for charge, cap in rows)
                self.assertEqual(any(chosen <= face for face in legal), passes)
                count += passes
            counts.append(count)
        self.assertEqual([32, 56, 80], counts)


# Referees. A machine has arcs (from, report, to), stops and winning stops.

def first_doubt(arcs, stops, wins):
    """Readings in the shortest record shared by a win and a loss, or None."""
    by_place = {}
    for u, report, v in arcs:
        by_place.setdefault(u, []).append((report, v))
    layer, seen, length = {(0, 0)}, {(0, 0)}, 0
    while layer:
        if any(x in stops and y in stops and (x in wins) != (y in wins) for x, y in layer):
            return length
        layer = {(u, v) for x, y in layer for r, u in by_place.get(x, ()) for q, v in by_place.get(y, ())
                 if r == q}-seen
        seen |= layer
        length += 1
    return None


def ladder(size):
    """Climb to the last state, fork to 0 and 1, then visit all pairs in alphabetical order."""
    arcs = [(i, ('up', i), i+1) for i in range(size-1)]+[(size-1, 'fork', 0), (size-1, 'fork', 1)]
    pairs = [(i, j) for i in range(size) for j in range(i+1, size)]
    for now, then in zip(pairs, pairs[1:]):
        arcs += [(a, now, b) for a, b in zip(now, then)]
    return arcs


class Referees(TestCase):
    def test_longest_first_doubt_for_early_stops(self):
        for n in range(2, 10):
            self.assertEqual(n*(n+1)//2-1, first_doubt(ladder(n), {n-2, n-1}, {n-1}))

    def test_longest_first_doubt_for_final_ends(self):
        self.assertEqual(1, first_doubt([(0, 'end', 'lost'), (0, 'end', 'won')], {'lost', 'won'}, {'won'}))
        for h in range(2, 10):
            arcs = ladder(h)+[(h-2, 'end', 'lost'), (h-1, 'end', 'won')]
            self.assertEqual(h*(h+1)//2, first_doubt(arcs, {'lost', 'won'}, {'won'}))

    def test_no_machine_with_two_states_needs_more(self):
        """All machines with two states and two reports, for every choice of stops."""
        moves, longest = [(u, r, v) for u in range(2) for r in 'ab' for v in range(2)], 0
        for mask in range(1 << len(moves)):
            arcs = [m for i, m in enumerate(moves) if mask >> i & 1]
            longest = max(longest, first_doubt(arcs, {0, 1}, {1}) or 0)
        self.assertEqual(2, longest)


if __name__ == '__main__':
    main()

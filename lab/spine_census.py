"""Independent word-based check of research/boards/spine_census.md. Python 3.10+.

python -B lab/spine_census.py                 # 4,096 labeled sources
python -B lab/spine_census.py --n 5           # 1,048,576 labeled sources
python -B lab/spine_census.py --graph 3030   # one shortest station list
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import product


BUDGET = 5


class Words:
    """A bit per literal interior word, ordered by length then lexicographically."""

    def __init__(self, n):
        if n not in (4, 5):
            raise ValueError("This small census covers four or five vertices.")
        self.k = k = n - 1  # absorbing goal, non-goal symbols 0 through k-1
        self.alphabet = "0123"[:k]
        self.words = []
        self.heads = [0] * k
        self.shifts = [[] for _ in range(k)]
        visits = [[0] * (BUDGET - 1) for _ in range(k)]
        for length in range(BUDGET):
            for letters in product(self.alphabet, repeat=length):
                word = "".join(letters)
                bit = 1 << len(self.words)
                self.words.append(word)
                for i, c in enumerate(self.alphabet):
                    for j in range(word.count(c)):
                        visits[i][j] |= bit
                if word:
                    i = int(word[0])
                    self.heads[i] |= bit
                    if len(self.shifts[i]) < length:
                        # Removing the first symbol moves a length-L word
                        # (i+1)*k**(L-1) slots earlier in this exact ordering.
                        self.shifts[i].append((0, (i + 1) * k**(length - 1)))
                    group, shift = self.shifts[i][-1]
                    self.shifts[i][-1] = group | bit, shift
        self.bits = {w: 1 << i for i, w in enumerate(self.words)}
        self.visits = [mask for row in visits for mask in row]

    def endings(self, rows):
        """All walks from 0 of up to four non-goal steps, by final vertex."""
        result = [0] * self.k

        def visit(u, word):
            result[u] |= self.bits[word]
            if len(word) < BUDGET - 1:
                for v, c in enumerate(self.alphabet):
                    if rows[u] & (1 << v):
                        visit(v, word + c)

        visit(0, "")
        return result

    def graphs(self):
        # Reuse the non-goal walks for every subset of last edges to goal k.
        # Source bit n*u+v means u -> v. No relabeling or symmetry reduction.
        for rows in product(range(1 << self.k), repeat=self.k):
            graph = sum(row << ((self.k + 1) * u) for u, row in enumerate(rows))
            choices = [(graph, 0)]
            for u, endings in enumerate(self.endings(rows)):
                last = 1 << ((self.k + 1) * u + self.k)
                choices += [(g | last, mask | endings) for g, mask in choices]
            yield from choices

    def lower(self, mask):
        # One contribution for each (symbol, j) with some word using
        # that symbol at least j times. The common endpoints are separate.
        return sum(bool(mask & visit) for visit in self.visits)

    @lru_cache(maxsize=16384)
    def fit(self, mask, room):
        """One common supersequence with at most 'room' symbols, or None."""
        if not mask:
            return ""
        if self.lower(mask) > room:
            return None
        for i, head in enumerate(self.heads):
            if not (mask & head):
                continue
            # Use this letter now for every word with this first symbol.
            rest = mask & ~head
            for group, shift in self.shifts[i]:
                rest |= (mask & group) >> shift
            suffix = self.fit(rest & ~1, room - 1)  # drop the empty word
            if suffix is not None:
                return self.alphabet[i] + suffix
        return None

    def shortest(self, mask):
        if not mask:
            raise ValueError("No accepted record.")
        # Every word starts at 0 and ends at k. Removing the first and
        # last positions of any witness still covers all interior words.
        lower = self.lower(mask)
        for size in range(lower, self.k * (BUDGET - 1) + 1):
            word = self.fit(mask & ~1, size)
            if word is not None:
                return "0" + word + str(self.k), lower + 2
        raise AssertionError("Repeating the whole alphabet four times suffices.")

    def example(self, graph):
        if not 0 <= graph < 1 << (self.k * (self.k + 1)):
            raise ValueError("Graph mask outside this population.")
        rows = [graph >> ((self.k + 1) * u) for u in range(self.k)]
        mask = 0
        for row, endings in zip(rows, self.endings(rows)):
            if row & (1 << self.k):
                mask |= endings
        if not mask:
            return {"graph": graph, "records": 0}
        spine, lower = self.shortest(mask)
        for i, interior in enumerate(self.words):
            if mask & (1 << i):
                cursor = iter(spine)
                if not all(c in cursor for c in "0" + interior + str(self.k)):
                    raise AssertionError("Missed record")
        return {"graph": graph, "records": mask.bit_count(), "spine": spine,
                "length": len(spine), "visit_bound": lower, "excess": len(spine) - lower}


def census(n=4):
    engine = Words(n)
    lengths, visits, excess = Counter(), Counter(), Counter()
    empty = records = 0
    winners = []
    high = -1
    for graph, mask in engine.graphs():
        if not mask:
            empty += 1
            continue
        records += mask.bit_count()
        spine, bound = engine.shortest(mask)
        gap = len(spine) - bound
        lengths[len(spine)] += 1
        visits[bound] += 1
        excess[gap] += 1
        if gap > high:
            winners.clear()
            high = gap
        if gap == high:
            winners.append(graph)
    total = 1 << (n * (n - 1))
    if empty + sum(lengths.values()) != total:
        raise AssertionError("Incomplete population")
    return {"total": total, "empty": empty, "successful": total - empty, "records": records,
            "length": dict(sorted(lengths.items())), "visit_bound": dict(sorted(visits.items())),
            "excess": dict(sorted(excess.items())), "max_excess_graphs": sorted(winners)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, choices=(4, 5), default=4)
    parser.add_argument("--graph", type=int, help="inspect one graph by row-major arc mask")
    args = parser.parse_args()
    result = census(args.n) if args.graph is None else Words(args.n).example(args.graph)
    for key, value in result.items():
        print(key, value)

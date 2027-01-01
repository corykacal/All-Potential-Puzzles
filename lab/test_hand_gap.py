"""The three-survivor hanging. Construction, exact small cases and lower certificates."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
import sys
import unittest


EXAMPLES = {
    3: "abABcbaBAC",
    4: "abAcBdbaDCdBcACD",
    5: "ebAcBdEbeaDECdBcAeCEDa",
    6: "aefbAcBdFEbfeaDFECdBcAefCEFD",
    7: "afgdeAbcaGFCDEgfBGFcbAdeBfgEDedEDCFG",
}


def construction(n):
    """Yield signed turns on pegs numbered 1 through n without materializing the word."""
    if not isinstance(n, int) or n < 3:
        raise ValueError("need at least three pegs")
    d = (n-1).bit_length()
    for bit in range((d-1).bit_length()):
        mask = sum(1 << j for j in range(d) if (j >> bit) & 1)
        for backwards, flip, sign in ((False, 0, 1), (True, mask, -1),
                                      (True, 0, 1), (False, mask, -1)):
            for k in range(1 << d):
                label = (k if not backwards else (1 << d)-1-k) ^ flip
                if label < n:
                    yield sign * (label+1)


def reduced(word, keep):
    """String version of deletion and free reduction."""
    stack = []
    for turn in word:
        if turn.lower() in keep:
            if stack and stack[-1] == turn.swapcase():
                stack.pop()
            else:
                stack.append(turn)
    return "".join(stack)


def works(word):
    pegs = sorted(set(word.lower()))
    return (all(not reduced(word, pair) for pair in combinations(pegs, 2))
            and all(reduced(word, triple) for triple in combinations(pegs, 3)))


def normalize(word):
    names = {}
    for x in word:
        if x not in names:
            peg = chr(97+len(names)//2)
            names[x] = peg
            names[x.swapcase()] = peg.upper()
    return "".join(names[x] for x in word)


def canonical(word):
    return min(normalize(v[i:]+v[:i]) for v in (word, word[::-1])
               for i in range(len(v)))


def extensions(base, size):
    """Insert a new balanced peg into the cyclic gaps. Keep raw words, even reducible ones."""
    old = sorted(set(base.lower()))
    new = chr(97+len(old))
    signs = ["".join(new.upper() if i in minus else new for i in range(size))
             for minus in combinations(range(1, size), size//2)]
    # Each pattern is indexed by the number of occurrences of a given old label
    # preceding each new turn. Cache the set of signs passing that two-peg test.
    projections = []
    for x in old:
        ordinal = [base[:i].lower().count(x) for i in range(len(base))]
        before = "".join(t for t in base if t.lower() == x)
        table = {}
        for slots in combinations_with_replacement(range(len(before)+1), size):
            possible = 0
            for j, signs_j in enumerate(signs):
                view = insert(before, slots, signs_j)
                if not reduced(view, (x, new)):
                    possible |= 1 << j
            table[slots] = possible
        projections.append((ordinal, table))
    for gaps in combinations_with_replacement(range(len(base)), size):
        choices = (1 << len(signs))-1
        for ordinal, table in projections:
            choices &= table[tuple(ordinal[i] for i in gaps)]
            if not choices:
                break
        while choices:
            j = (choices & -choices).bit_length()-1
            choices ^= 1 << j
            word = insert(base, gaps, signs[j])
            if all(reduced(word, (x, y, new)) for x, y in combinations(old, 2)):
                yield word, gaps, signs[j]


def insert(word, gaps, signs):
    out = []
    prev = 0
    for k, x in zip(gaps, signs):
        out.extend((word[prev:k], x))
        prev = k
    out.append(word[prev:])
    return "".join(out)


def grow(bases, size):
    return {canonical(w) for base in bases for w, _, _ in extensions(base, size)}


def merge_two(base, s, t):
    """All ways two six-turn templates can share the fixed four-peg core."""
    first = dict(zip(*s))
    second = {k: c.replace("e", "f").replace("E", "F") for k, c in zip(*t)}
    shared = sorted(first.keys() & second.keys())
    for bits in product((0, 1), repeat=len(shared)):
        order = dict(zip(shared, bits))
        out = []
        for k, x in enumerate(base):
            pair = first.get(k, "") + second.get(k, "")
            out.extend((pair[::-1] if order.get(k) else pair, x))
        word = "".join(out)
        if works(word):
            yield "".join(map(str, bits)), word


def independent(word, keep):
    """Reduce signed integers by removing adjacent inverse pairs, rightmost first."""
    items = [x for x in word if abs(x) in keep]
    i = len(items)-2
    while i >= 0:
        if items[i] == -items[i+1]:
            del items[i:i+2]
            i = min(i, len(items)-2)
        else:
            i -= 1
    return items


def audit_sixes():
    """Independent enumeration by absolute positions in the 22-letter word."""
    count = 0
    for base in ("abABcdbaDCdcBACD", EXAMPLES[4]):
        found = []
        for slots in combinations(range(21), 6):
            for minus in combinations(slots[1:], 3):
                old = iter(base)
                word = "".join("E" if i in minus else "e" if i in slots else next(old)
                               for i in range(22))
                count += 1
                if all(not reduced(word, ("e", x)) for x in "abcd") and works(word):
                    found.append(word)
        expected = [w for w, _, _ in extensions(base, 6)]
        if sorted(found) != sorted(expected):
            raise AssertionError("the two extension counts disagree")
        print(base, len(found), "passing words")
    print(count, "signed placements checked")


class ThreeSurvivors(unittest.TestCase):
    def test_every_survivor_subset(self):
        for n, size in zip(range(3, 8), (10, 16, 22, 28, 36)):
            raw = EXAMPLES[n]
            self.assertEqual(len(raw), size)
            self.assertTrue(works(raw))
            numbers = [(ord(x.lower())-96)*(1 if x.islower() else -1) for x in raw]
            for r in range(n+1):
                for keep in combinations(range(1, n+1), r):
                    self.assertEqual(bool(independent(numbers, keep)), r >= 3)
        self.assertFalse(works(EXAMPLES[5][1:]))

    def test_four_turn_classification(self):
        bases = {"aaAA", "aAaA"}
        for count in (18, 7, 2):
            bases = grow(bases, 4)
            self.assertEqual(len(bases), count)
        self.assertEqual(bases, {"abABcdbaDCdcBACD", EXAMPLES[4]})
        self.assertEqual(grow(bases, 4), set())

    def test_thin_peg_profiles(self):
        two = grow({"aA"}, 4)
        three = grow(two, 4)
        self.assertEqual((len(two), len(three)), (5, 1))
        self.assertEqual(three, {canonical(EXAMPLES[3])})
        self.assertFalse(grow(three, 4))
        self.assertFalse(grow(three, 6))

    def test_six_turn_templates(self):
        self.assertFalse(list(extensions("abABcdbaDCdcBACD", 6)))
        base = EXAMPLES[4]
        records = list(extensions(base, 6))
        self.assertEqual({canonical(w) for w, _, _ in records}, {canonical(EXAMPLES[5])})
        templates = [(slots, signs) for _, slots, signs in records]
        self.assertEqual(templates,
                         [((1, 6, 7, 9, 14, 15), "eEeEeE"),
                          ((2, 3, 5, 10, 11, 13), "eEeEeE")])
        merged = [list(merge_two(base, a, b))
                  for a, b in combinations_with_replacement(templates, 2)]
        self.assertEqual([[bits for bits, _ in records] for records in merged],
                         [["011100", "100011"], [], ["000111", "111000"]])
        self.assertEqual({canonical(w) for group in merged for _, w in group},
                         {canonical(EXAMPLES[6])})
        for group in (merged[0], merged[2]):
            for code, _ in group:
                packets = ["efg"[::-1] if x == "1" else "efg" for x in code]
                trial = "".join(p.upper() if k % 2 else p for k, p in enumerate(packets))
                self.assertFalse(reduced(trial, "efg"))

    def test_direct_gap_cross_check(self):
        # No sign masks or compatibility cache. Try every placement of four
        # turns among each shorter core with the same symmetry conventions.
        for base in ("aaAA", "aAaA", EXAMPLES[3], "abABcdbaDCdcBACD", EXAMPLES[4]):
            old = len(set(base.lower()))
            new = chr(97+old)
            expected = set()
            for slots in combinations(range(len(base)+3), 4):
                for plus in slots[1:]:
                    it = iter(base)
                    candidate = "".join(new if k in (slots[0], plus)
                                        else new.upper() if k in slots else next(it)
                                        for k in range(len(base)+4))
                    if works(candidate):
                        expected.add(canonical(candidate))
            self.assertEqual(grow({base}, 4), expected)

    def test_detector_boundary(self):
        detectors = {}
        for v in permutations("abc"):
            j = "".join(v)
            w = "abc" + j[::-1].upper() + "cba" + j.upper()
            self.assertTrue(all(not reduced(w, pair) for pair in combinations("abc", 2)))
            detectors[j] = reduced(w, "abc")
        self.assertEqual(detectors, {"abc": "", "acb": "abcBCAcbCB",
                                     "bac": "abABcbaBAC", "bca": "abcACBcbaBCA",
                                     "cab": "abcBAbaCAB", "cba": ""})
        for blocks in product(filter(bool, detectors.values()), repeat=3):
            self.assertTrue(reduced("".join(blocks), "abc"))

    def test_homogeneous_triples(self):
        # Rebuild the total order of occurrences from identical pair shuffles,
        # independently of the packet argument in the paper.
        for r in (2, 4, 6):
            homogeneous = 0
            for extra in combinations(range(1, 2*r), r-1):
                left = (0,) + extra
                right = tuple(i for i in range(2*r) if i not in left)
                # Each occurrence starts with i predecessors in its own peg.
                # In the pair shuffle its total rank minus i counts the other peg.
                order = []
                for j, name in enumerate("abc"):
                    for i in range(r):
                        rank = i + (2-j)*(left[i]-i) + j*(right[i]-i)
                        order.append((rank, name, i))
                order.sort()
                if [x[0] for x in order] != list(range(3*r)):
                    continue
                homogeneous += 1
                for minus in combinations(range(1, r), r//2):
                    word = "".join(c.upper() if i in minus else c for _, c, i in order)
                    if not reduced(word, "ab"):
                        self.assertFalse(reduced(word, "abc"))
            self.assertEqual(homogeneous, 3**(r-1))

    def test_generated_sizes(self):
        for n in (3, 4, 5, 7, 8, 9, 13, 16, 17, 23, 31, 33):
            word = tuple(construction(n))
            t = ((n-1).bit_length()-1).bit_length()
            self.assertEqual(Counter(map(abs, word)), {i: 4*t for i in range(1, n+1)})
            for r in (2, 3):
                for keep in combinations(range(1, n+1), r):
                    self.assertEqual(bool(independent(word, keep)), r == 3)
        with self.assertRaises(ValueError):
            list(construction(2))


if __name__ == "__main__":
    if sys.argv[1:] == ["--audit"]:
        audit_sixes()
    elif sys.argv[1:2] == ["--show"]:
        n = int(sys.argv[2])
        if n in EXAMPLES:
            print("Shortest example", EXAMPLES[n])
        print("General construction")
        for index, x in enumerate(construction(n), 1):
            print(x, end="\n" if index % n == 0 else " ")
    else:
        unittest.main()

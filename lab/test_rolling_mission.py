"""Independent six-face checks for research/puzzles/rolling_mission.md. No output files."""
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, groupby, permutations, product
import unittest


# A frame lists the labels now pointing east, west, north, south, up and down.
START = "EWNSUD"
ROLL = {d: tuple(START.index(c) for c in after) for d, after in {
    "E": "UDNSWE", "W": "DUNSEW", "N": "EWUDSN", "S": "EWDUNS",
}.items()}
DELTA = {"N": (0, 1), "S": (0, -1), "E": (1, 0), "W": (-1, 0)}
REVERSE = dict(zip("NSEW", "SNWE"))
LANE = {
    "U": "NNEEEESS", "I": "SSEEEENN", "X": "SEESEENN", "Y": "SESEENEN",
    "Z": "SEESENNE", "R": "SESENEEN", "Q": "SESENENE", "A": "SSEEENEN",
    "B": "SSEENENE", "C": "SSENEEEN", "D": "SESEENNE", "F": "SESENNEE",
    "G": "SSENENEE",
}


@lru_cache(None)
def roll(frame, word):
    for direction in word:
        frame = "".join(frame[i] for i in ROLL[direction])
    return frame


def stretch(lane, q):
    cut = lane.index("E", lane.index("E") + 1)
    return lane[:cut] + "E" * (4*q) + lane[cut:]


def lanes(length, confined=True):
    """Enumerate simple paths to (4,0), with or without the lower-strip limits."""
    def visit(x, y, word, visited):
        if len(word) + abs(4-x) + abs(y) > length:
            return
        if (x, y) == (4, 0):
            if len(word) == length:
                yield word
            return
        for direction, (dx, dy) in DELTA.items():
            u, v = x + dx, y + dy
            if confined and (dx < 0 or not -2 <= v <= 0 or u > 4):
                continue
            if (u, v) not in visited:
                yield from visit(u, v, word + direction, visited | {(u, v)})
    yield from visit(0, 0, "", {(0, 0)})


def courses(seq, connector=2):
    """Enumerate route choices by tipping the die, without a parity test."""
    states = [(0, START)]
    for i, letter in enumerate(seq):
        states = [(bits | (b << i), roll(frame, LANE[k] + "E"*connector))
                  for bits, frame in states for b, k in enumerate(("U", letter))]
    goal = roll(START, "E"*(connector*len(seq)))
    return {bits for bits, frame in states if frame == goal}


def count_components(words, width):
    """Search the graph of explicit legal words, testing each pair of endpoints."""
    unseen = set(words)
    components = 0
    while unseen:
        components += 1
        todo = [unseen.pop()]
        while todo:
            x = todo.pop()
            for y in list(unseen):
                diff = x ^ y
                span = diff.bit_length() - (diff & -diff).bit_length() + 1
                if span <= width:
                    unseen.remove(y)
                    todo.append(y)
    return components


def board(seq, q):
    """Draw only listed links. Label directed steps at the two lane mouths."""
    adj = defaultdict(list)
    hub = (0, 0)
    seen = {hub}
    for i, letter in enumerate(seq):
        end = hub[0] + 4 + 4*q, 0
        for k in ("U", letter, None):
            p = hub if k else end
            word = stretch(LANE[k], q) if k else "EEEE"
            for j, d in enumerate(word):
                dx, dy = DELTA[d]
                v = p[0] + dx, p[1] + dy
                entering = k == letter and j == 0
                exiting = k == letter and j == len(word)-1
                adj[p].append((v, d, entering, (1 << i) if exiting else 0))
                adj[v].append((p, REVERSE[d], False, 0))
                if not (k == letter and j == len(word)-1):
                    assert v not in seen
                seen.add(v)
                p = v
            if k:
                assert p == end
            else:
                hub = p
    return adj, hub


def stamped_distance(seq, q):
    """BFS over single rolls. Partial reversals and retreat across hubs are allowed."""
    adj, finish = board(seq, q)
    start = ((0, 0), START, 0, False)
    queue = deque([start])
    dist = {start: 0}
    full = (1 << len(seq)) - 1
    while queue:
        state = queue.popleft()
        p, frame, stamps, active = state
        if (p, frame, stamps) == (finish, START, full):
            return dist[state]
        for v, direction, entering, stamp in adj[p]:
            # The lower lane may touch the horizontal axis at an interior cell.
            # Junctions are exactly the corners with degree 3 and the origin.
            inside = (entering or active) and len(adj[v]) == 2 and v != (0, 0)
            nxt = v, roll(frame, direction), stamps | (stamp if active else 0), inside
            if nxt not in dist:
                queue.append(nxt)
                dist[nxt] = dist[state] + 1
    raise AssertionError("No stamped route")


class RollingMissionTests(unittest.TestCase):
    def test_complete_lane_library(self):
        strip = set(lanes(8))
        self.assertEqual(len(strip), 40)
        lower = {v for k, v in LANE.items() if k != "U"}
        self.assertTrue(lower <= strip)
        frames = {roll(START, v) for v in lower}
        self.assertEqual(len(frames), 12)
        self.assertEqual(frames, {roll(START, v) for v in strip})
        for length in (4, 6):
            free = set(lanes(length, confined=False))
            self.assertEqual(len(free), 1 if length == 4 else 20)
            self.assertNotIn("WENSDU", {roll(START, v) for v in free})

    def test_lane_frames(self):
        for q in range(4):
            for k, expected in zip("UXYZRQ", (
                    START, "EWSNDU", "WENSDU", "WESNUD", "UDEWNS", "NSUDEW")):
                self.assertEqual(roll(START, stretch(LANE[k], q)), expected)
            board("XYZRQ", q)

    def test_local_changes(self):
        for n in range(1, 8):
            for seq in product("XYZ", repeat=n):
                words = courses(seq)
                runs = [len(list(g)) for _, g in groupby(seq)]
                self.assertEqual(len(words), 1 << (n - min(2, len(set(seq)))))
                for w in range(2, n+1):
                    long_runs = sum(length >= w-1 for length in runs[1:-1])
                    self.assertEqual(count_components(words, w), 1 << long_runs, (seq, w))

    def test_histograms(self):
        for r in (1, 2, 3):
            n = 3*r
            block = "X"*r + "Y"*r + "Z"*r
            boards = set(permutations(block)) if r <= 2 else {block, "XYZ"*r}
            for seq in boards:
                words = courses(seq)
                missing = set()
                for k in range(2*r+1):
                    for columns in combinations(range(n), k):
                        mask = sum(1 << j for j in columns)
                        counts = Counter(x & mask for x in words)
                        if len(counts) < (1 << k):
                            self.assertEqual(k, 2*r)
                            missing.add(((1 << n)-1) ^ mask)
                        else:
                            self.assertEqual(set(counts.values()), {1 << (n-2-k)})
                expected = {sum(1 << j for j in range(n) if seq[j] == c) for c in "XYZ"}
                self.assertEqual(missing, expected)

    def test_hand_case(self):
        for seq, widths in [("XXYYZZ", (2, 2, 1)), ("XYZXYZ", (16, 1, 1))]:
            words = courses(seq)
            self.assertEqual(tuple(count_components(words, w) for w in (2, 3, 4)), widths)
            self.assertIn(0b010101, words)
        self.assertEqual(courses("XRXQ", 4), {0, 5, 10})

    def test_stamped_crossings(self):
        for seq in set(permutations("XXRQ")):
            alternating = seq[0] == seq[2] or seq[1] == seq[3]
            for q in (0, 1, 3):
                length = 8 + 4*q
                expected = 4*(length+4) + (4*length if alternating else 0)
                self.assertEqual(stamped_distance(seq, q), expected, (seq, q))


if __name__ == "__main__":
    unittest.main()

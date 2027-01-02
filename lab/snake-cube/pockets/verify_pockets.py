"""Independent check of Pockets boards. Shares no code or tables with pockets.js.

Here the cube is six arrows: where[shape] is the direction in space in which the
pocket of that shape points. A roll turns all six arrows about a horizontal axis.
pockets.js numbers 24 poses and packs positions into integers instead. Routes are
counted walking forward and again walking back. The play measures are taken from
the written definitions: every shortest route and every pickup order is listed.

Run: python3 -B verify_pockets.py [boards.json]
"""
import json
import random
import sys
from collections import Counter
from itertools import permutations
from pathlib import Path

MOVE = {"E": (1, 0), "N": (0, 1), "W": (-1, 0), "S": (0, -1)}
DOWN = (0, 0, -1)
# star down, disc up, square north, plus south, clover east, spark west
REFERENCE = (DOWN, (0, 0, 1), (0, 1, 0), (0, -1, 0), (1, 0, 0), (-1, 0, 0))


def tip(where, d):
    """Turn every arrow 90 degrees so that up goes to the side d."""
    dx, dy = MOVE[d]
    # up -> d, d -> down: along' = z, z' = -along, the part across stays.
    return tuple((v[0] - (v[0] * dx + v[1] * dy) * dx + v[2] * dx,
                  v[1] - (v[0] * dx + v[1] * dy) * dy + v[2] * dy,
                  -(v[0] * dx + v[1] * dy)) for v in where)


def twisted(k):
    """The cube set down k quarter turns counterclockwise, seen from above."""
    where = REFERENCE
    for _ in range(k):
        where = tuple((-y, x, z) for x, y, z in where)
    return where


class Board:
    def __init__(self, side, cells):
        assert len(cells) == side * side and sorted(cells.replace(".", "").replace("#", "")) == list("012345")
        self.floor, self.peg = set(), {}
        for i, ch in enumerate(cells):
            at = (i % side, side - 1 - i // side)
            if ch != "#":
                self.floor.add(at)
            if ch.isdigit():
                self.peg[at] = int(ch)
        self.star = next(at for at, k in self.peg.items() if k == 0)

    def begin(self, k):
        return self.star, twisted(k), frozenset([0])

    def roll(self, state, d):
        at, where, got = state
        to = (at[0] + MOVE[d][0], at[1] + MOVE[d][1])
        if to not in self.floor:
            return None
        where = tip(where, d)
        peg = self.peg.get(to)
        if peg is not None and peg not in got:
            if where[peg] != DOWN:
                return None
            got = got | {peg}
        return to, where, got

    def moves(self, state):
        return [(d, t) for d in "ENWS" if (t := self.roll(state, d))]


def explore(board, begin):
    """Everything that can happen from one start: distances and ways onward."""
    far, graph, layer = {begin: 0}, {}, [begin]
    while layer:
        nxt = []
        for s in layer:
            graph[s] = board.moves(s)
            for _, t in graph[s]:
                if t not in far:
                    far[t] = far[s] + 1
                    nxt.append(t)
        layer = nxt
    return far, graph


def to_win(graph):
    """Fewest rolls to a full cube from every position that can still win."""
    into = {s: [] for s in graph}
    for s, m in graph.items():
        for _, t in m:
            into[t].append(s)
    left = {s: 0 for s in graph if len(s[2]) == 6}
    queue = list(left)
    for s in queue:
        for r in into[s]:
            if r not in left:
                left[r] = left[s] + 1
                queue.append(r)
    return left


def never_lost(board, k):
    """Either every position reached from twist k can win, or none can. Returns par or None."""
    begin = board.begin(k)
    far, graph = explore(board, begin)
    left = to_win(graph)
    assert len(left) in (0, len(graph)), "a lost position"
    for s, m in graph.items():
        for d, t in m:  # every roll can be rolled back, and keeps the peg it took
            back = {"E": "W", "W": "E", "N": "S", "S": "N"}[d]
            r = board.roll(t, back)
            assert r and r[:2] == s[:2] and r[2] == t[2]
        if left:
            assert left[s] <= far[s] + left[begin]
    # Parity: seen from one start, a cell never meets more than 12 of the 24 poses.
    per = {}
    for at, where, _ in graph:
        per.setdefault(at, set()).add(where)
    assert max(map(len, per.values())) <= 12
    return left.get(begin), far, graph, left


def all_routes(graph, left, s):
    if left[s] == 0:
        return [[]]
    return [[(d, t)] + r for d, t in graph[s] if left[t] == left[s] - 1 for r in all_routes(graph, left, t)]


def nearest(board, s):
    """Rolls to a nearest peg that fits, and every landing at that distance."""
    seen, layer, n = {s}, [s], 0
    while layer:
        n += 1
        hits, nxt = set(), []
        for a in layer:
            for _, t in board.moves(a):
                if t[2] != s[2]:
                    hits.add(t)
                elif t not in seen:
                    seen.add(t)
                    nxt.append(t)
        if hits:
            return n, hits
        layer = nxt
    return None


def greedy(board, s, memo):
    if len(s[2]) == 6:
        return 0, 0.0
    if s not in memo:
        n, hits = nearest(board, s)
        g = [greedy(board, t, memo) for t in hits]
        memo[s] = n + min(a for a, _ in g), n + sum(b for _, b in g) / len(g)
    return memo[s]


def workable(board, begin, order):
    """Can the pegs be taken in exactly this order? Carries the full set of positions."""
    now = {begin}
    for peg in order:
        seen, queue, landed = set(now), list(now), set()
        for s in queue:
            for _, t in board.moves(s):
                if t[2] == s[2]:
                    if t not in seen:
                        seen.add(t)
                        queue.append(t)
                elif t[2] - s[2] == {peg}:
                    landed.add(t)
        if not landed:
            return False
        now = {min(landed)}  # one landing is enough: the others can be reached from it
    return True


def walk(board, par, tries, rng):
    """Share of random players who finish within 3*par rolls."""
    won = 0
    for _ in range(tries):
        s, last = board.begin(rng.randrange(4)), None
        for _ in range(3 * par):
            m = board.moves(s)
            on = [x for x in m if x[0] != last] or m
            d, s = rng.choice(on)
            last = {"E": "W", "W": "E", "N": "S", "S": "N"}[d]
            if len(s[2]) == 6:
                won += 1
                break
    return won / tries


def check(b, rng, tries):
    board = Board(b["side"], b["cells"])
    assert board.star == (b["start"]["x"], b["start"]["y"])
    runs = [never_lost(board, k) for k in range(4)]
    pars = [r[0] for r in runs]
    assert pars == b["pars"] and min(pars) == b["par"] == pars[b["twist"]] == len(b["path"]), (b["id"], pars)
    # Count the shortest solutions forward, and list them walking back from the wins.
    ways, routes = 0, []
    for k, (par, far, graph, left) in enumerate(runs):
        if par != b["par"]:
            continue
        count = Counter({board.begin(k): 1})
        for _ in range(par):
            nxt = Counter()
            for s, n in count.items():
                for _, t in graph[s]:
                    if far[t] == far[s] + 1:
                        nxt[t] += n
            count = nxt
        ways += sum(n for s, n in count.items() if len(s[2]) == 6)
        routes += [(board.begin(k), r) for r in all_routes(graph, left, board.begin(k))]
    assert ways == len(routes) == b["ways"], (b["id"], ways, len(routes))
    # Replay the published route and its pickups. A spoiled copy must fail.
    s, seen = board.begin(b["twist"]), [{"step": 0, "shape": 0}]
    for i, d in enumerate(b["path"]):
        t = board.roll(s, d)
        assert t, (b["id"], "roll", i + 1)
        seen += [{"step": i + 1, "shape": k} for k in t[2] - s[2]]
        s = t
    assert len(s[2]) == 6 and seen == b["pickups"]
    assert "".join(d for d, _ in next(r for q, r in routes if "".join(d for d, _ in r) == b["path"])) == b["path"]
    # The measures, from their definitions.
    choices, stretch, leg = [], 0, 0
    for begin, r in routes:
        s, last, good, run, wait = begin, None, 0, 0, 0
        for d, t in r:
            on = [x for x, _ in board.moves(s) if x != last]
            good, run = (good + 1, 0) if len(on) > 1 else (good, run + 1)
            stretch, wait = max(stretch, run), wait + 1
            if t[2] != s[2]:
                leg, wait = max(leg, wait), 0
            s, last = t, {"E": "W", "W": "E", "N": "S", "S": "N"}[d]
        choices.append(good)
    memo = {}
    g = [greedy(board, board.begin(k), memo) for k in range(4)]
    pegs = [at for at in board.peg]
    got = dict(par=b["par"], ways=ways, choices=min(choices), stretch=stretch, leg=leg,
               orders=min(sum(workable(board, board.begin(k), o) for o in permutations(range(1, 6))) for k in range(4)),
               greedy=min(a for a, _ in g), typical=round(sum(x for _, x in g) / 4, 3),
               first=max(nearest(board, board.begin(k))[0] for k in range(4)),
               touch=sum((x + 1, y) in pegs for x, y in pegs) + sum((x, y + 1) in pegs for x, y in pegs),
               positions=len(set().union(*(r[2] for r in runs))))
    for name, v in got.items():
        assert abs(b["measure"][name] - v) < 2e-3, (b["id"], name, b["measure"][name], v)
    if tries:
        seen, p = walk(board, b["par"], tries, rng), b["measure"]["luck"]
        assert abs(seen - p) < 4.5 * (p * (1 - p) / tries) ** .5 + 1e-9, (b["id"], "luck", seen, p)
    return got


if __name__ == "__main__":
    group, todo = {REFERENCE}, [REFERENCE]
    for a in todo:
        for d in MOVE:
            n = tip(a, d)
            if n not in group:
                group.add(n)
                todo.append(n)
    assert len(group) == 24 and all(twisted(k) in group for k in range(4))
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("boards.json")
    data = json.loads(path.read_text())
    rng, lengths = random.Random(1), {}
    for b in data["boards"] + data["alternates"]:
        level = data["levels"][b["level"]]
        m = check(b, rng, 4000 if b in data["boards"] else 0)
        need = level["need"]
        assert b["par"] == level["par"] and b["cells"].count("#") == level["posts"] and b["side"] == level["side"]
        assert all(m[k] >= need[k] - 1e-3 for k in ("choices", "orders", "greedy", "typical"))
        assert all(m[k] <= need[k] for k in ("stretch", "leg", "first", "touch"))
        lengths.setdefault(b["level"], set()).add(m["par"])
        print(f'{b["id"]:12} par {m["par"]}  twists {b["pars"]}  {m["ways"]} route(s)  {m["positions"]} positions  ok', flush=True)
    order = [lengths[k] for k in sorted(lengths)]
    assert all(max(a) < min(b) for a, b in zip(order, order[1:])), "levels out of order"
    # The longest board for each number of posts really is that long. That no board
    # is longer comes from the search of all boards and is not repeated here.
    for r, n in zip(data["records"], data["census"]["longest"], strict=True):
        board = Board(r["side"], r["cells"])
        pars = [never_lost(board, k)[0] for k in range(4)]
        assert pars == r["pars"] and min(pars) == r["par"] == n and len(r["path"]) == n
        s = board.begin(r["twist"])
        for d in r["path"]:
            s = board.roll(s, d)
        assert len(s[2]) == 6
        print(f'{r["posts"]} post(s): a board of par {n}  ok', flush=True)
    # Nobody gets stuck: also on boards that were never picked for anything.
    won = lost = 0
    for i in range(40):
        side = 5 if i % 8 == 7 else 4
        cells = list("012345" + "#" * rng.randrange(7) + "." * 25)[:side * side]
        rng.shuffle(cells)
        board = Board(side, "".join(cells))
        for k in range(4):
            par = never_lost(board, k)[0]
            won, lost = won + (par is not None), lost + (par is None)
    assert won > 20 and lost > 20
    print(f"{len(data['boards'] + data['alternates'])} boards agree with pockets.js; levels strictly ordered.")
    print(f"40 random boards, 160 starts: {won} can be won and then so can every position reached, "
          f"{lost} cannot be won from the start or from anywhere after it.")

"""Independent check of Keyed Cube boards. Shares no code or state with keyed.js.

The cube is a dict of six named faces, each holding a hole letter and the
direction its arrow points in space. Rolling moves the dict entries. keyed.js
instead uses numbered frames and bit masks. Routes are counted here by walking
forward layer by layer, and again by walking back from the wins.

Run: python3 -B verify_keyed.py [boards.json]
"""
import json, sys
from collections import Counter
from pathlib import Path

STEP = {"N": (0, 1), "E": (1, 0), "S": (0, -1), "W": (-1, 0)}
AHEAD = {"N": "north", "E": "east", "S": "south", "W": "west"}
BACK = {"north": "south", "south": "north", "east": "west", "west": "east"}
SIDES = ("top", "bottom", "north", "south", "east", "west")


def turn(d):
    """Where each side of space goes when the cube tips toward d."""
    a = AHEAD[d]
    m = {s: s for s in SIDES}
    m.update({"top": a, a: "bottom", "bottom": BACK[a], BACK[a]: "top"})
    return m


TURN = {d: turn(d) for d in STEP}


def fresh(cube):
    # Arrows: one fixed direction per face, enough to see which way it is turned.
    arrow = {"top": "north", "bottom": "north", "north": "top",
             "south": "top", "east": "top", "west": "top"}
    return tuple(sorted((s, cube[s], arrow[s]) for s in SIDES))


def roll(c, d):
    m = TURN[d]
    return tuple(sorted((m[s], hole, m[arrow]) for s, hole, arrow in c))


class Board:
    def __init__(self, b):
        self.cols, self.rows = b["cols"], b["rows"]
        assert len(b["cells"]) == self.rows and all(len(r) == self.cols for r in b["cells"])
        self.peg = {(x, self.rows - 1 - r): ch
                    for r, row in enumerate(b["cells"]) for x, ch in enumerate(row) if ch != "#"}
        self.start = (b["start"]["x"], b["start"]["y"])
        self.cube = fresh(b["cube"])
        assert len(set(b["cube"].values())) == 6, "six different holes"
        stars = [p for p, ch in self.peg.items() if ch == "S"]
        assert len(stars) == 1
        self.star = stars[0]
        assert [p for p, ch in self.peg.items() if ch == "M"] == [self.start]
        assert b["cube"]["bottom"] == "M"

    def seats(self, at, c):
        peg = self.peg.get(at)
        if peg is None:
            return False
        if peg == ".":
            return True
        hole, arrow = next((h, a) for s, h, a in c if s == "bottom")
        # The half moon is the only peg that must also point the right way.
        return hole == peg and (peg != "M" or arrow == "north")

    def moves(self, s):
        at, c = s
        if at == self.star:
            return
        for d, (dx, dy) in STEP.items():
            n = (at[0] + dx, at[1] + dy)
            k = roll(c, d)
            if self.seats(n, k):
                yield d, (n, k)


def check(b):
    g = Board(b)
    begin = (g.start, g.cube)
    assert g.seats(*begin)
    # Forward layers over the whole reachable space, with route counts.
    seen, layer, n, ways = {begin: 0}, Counter({begin: 1}), 0, None
    while layer:
        won = sum(k for s, k in layer.items() if s[0] == g.star)
        if won and ways is None:
            length, ways = n, won
        nxt = Counter()
        for s, k in layer.items():
            for _, t in g.moves(s):
                if seen.get(t, n + 1) == n + 1:
                    seen[t] = n + 1
                    nxt[t] += k
        layer, n = nxt, n + 1
    assert ways is not None, "no solution"
    # Backward from every win: distance to win for every reachable state.
    into = {s: [] for s in seen}
    for s in seen:
        for _, t in g.moves(s):
            into[t].append(s)
    left = {s: 0 for s in seen if s[0] == g.star}
    queue = list(left)
    for s in queue:
        for r in into[s]:
            if r not in left:
                left[r] = left[s] + 1
                queue.append(r)
    assert len(left) == len(seen), "a position that cannot win"
    memo = {}

    def routes(s):
        if s[0] == g.star:
            return 1
        if s not in memo:
            memo[s] = sum(routes(t) for _, t in g.moves(s) if left[t] == left[s] - 1)
        return memo[s]
    assert left[begin] == length and routes(begin) == ways
    # Each move has its reverse, except that the star ends the game.
    for s in seen:
        for _, t in g.moves(s):
            assert t[0] == g.star or any(r == s for _, r in g.moves(t))
    # Roll parity: no cell ever meets more than 12 of the 24 frames, and each
    # face lands on a given cell in two turns at most.
    per = Counter(at for at, _ in seen)
    assert max(per.values()) <= 12
    turns = {}
    for at, c in seen:
        hole, arrow = next((h, a) for s, h, a in c if s == "bottom")
        turns.setdefault((at, hole), set()).add(arrow)
    assert all(len(v) == 1 or (len(v) == 2 and BACK[min(v)] == max(v)) for v in turns.values())
    # Replay the published solution, and a spoiled copy of it must fail.
    s = begin
    for d in b["solution"]:
        s = dict(g.moves(s))[d]
    assert s[0] == g.star and next(h for side, h, _ in s[1] if side == "bottom") == "S"
    assert len(b["solution"]) == length
    wrong = 0
    for at, c in seen:
        if at != g.star:
            for d, (dx, dy) in STEP.items():
                if (at[0] + dx, at[1] + dy) == g.star and not g.seats(g.star, roll(c, d)):
                    wrong += 1
    m = b["measure"]
    got = dict(rolls=length, routes=ways, states=sum(at != g.star for at, _ in seen),
               winStates=per[g.star], cellsUsed=len(per), wrongAtStar=wrong, stuck=0)
    for k, v in got.items():
        assert m[k] == v, (b["id"], k, m[k], v)
    return got


if __name__ == "__main__":
    c = fresh(dict(zip(SIDES, "abcdef")))
    group, todo = {c}, [c]
    for a in todo:
        for d in STEP:
            n = roll(a, d)
            if n not in group:
                group.add(n)
                todo.append(n)
    assert len(group) == 24
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("boards.json")
    data = json.loads(path.read_text())
    every = data["boards"] + data.get("alternates", [])
    lengths = {}
    for b in every:
        assert Counter("".join(b["cells"])) == Counter(data["bag"]), "bag of pegs"
        r = check(b)
        lengths.setdefault(b["level"], set()).add(r["rolls"])
        print(f'{b["id"]:10} {r["rolls"]:3} rolls  {r["routes"]} route(s)  {r["states"]:4} positions  ok')
    order = [lengths[k] for k in sorted(lengths)]
    assert all(max(a) < min(b) for a, b in zip(order, order[1:])), "levels out of order"
    print(f"{len(every)} boards agree with keyed.js; levels strictly ordered")

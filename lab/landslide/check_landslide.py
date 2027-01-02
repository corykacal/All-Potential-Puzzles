# STILL MISSING: a run on the stored boxes. There are none yet, so for now only the box that must be refused is checked.
"""Second opinion on the Landslide boxes, from a solver that shares nothing with the program that finds them.

    py -3 -B lab/landslide/check_landslide.py [boxes.json, or - to read from a pipe] [all]

A box is a picture: one letter for each bar, o for the coin, dots for free cells and > after the row of the
slot. A tip sends the coin and all bars of that direction to one side at once. In a picture that is simple:
between two standing bars the letters keep their order and the free cells go to the other end.

For every box:
- the floor has 7 by 7 cells, and bars of 4, 3, 2 and 2 cells lie in both directions
- the fewest tips that free the coin, and the number of positions tips can reach, the won ones included
- the reset: with the coin in the hand, tips left, back, right, front, twice round, bring the bars from every
  legal laying to the stored home
- the start: from home the box is tipped left, the coin goes in through the slot, and the tips stored as end follow
- every position that any handling can reach, counted one single step of one piece at a time, also with the coin
  taken out and put in again: tips free the coin from all of them
- blind shaking with full strokes: the exact chance to free the coin within 150 strokes, for eight habits
For three boxes of every level, or for all of them on request:
- blind shaking with short strokes, for the same habits, played with dice

A bar left between two cells adds nothing. Rounding every place down gives a position that single steps reach
(grid_motion in index/theorems.md), and one tip to the left and one to the back bring both to the same place.
"""
import json, os, random, re, sys

SIDES, ROUND = "LBRF", 150
LIMITS = {2: .05, 3: .05, 4: .05}                                              # level: most that blind shaking may free
HABITS = "any", 1, 2, 3, "LB", "LF", "RB", "RF"
# Two boxes that must be refused, and why.
BROKEN = [
    ({"level": 3, "start": ["...AAA", ".BBC..", "...C..", "..DEEF", ".GD..F", ".GHHoF>"], "tilts": 19, "positions": 678},
     ["20 tilts, stored 19", "679 positions, stored 678", "another floor, slot or set of bars", "9 places are left after the reset",
      "21.4% for blind shaking 2 with short strokes"]),
    ({"level": 2, "start": [".....BH", ".AAAABH", "o.GG.BF", ".....BF", "D......", "D......", "DCCCEE.>"], "tilts": 12, "positions": 79,
      "home": [".......", "AAAA...", "GG...BH", ".....BH", "D....BF", "D....BF", "D.CCCEE"], "end": "LBRFL"},
     ["the reset ends in another place than the stored home", "home and end do not give the start",
      "8 dead ends at rest from careless handling, such as o....BHAAAA.BHGG...BFD....BFD......D......CCCEE..",
      "9.0% for blind shaking any with full strokes"])]


def slide(line, movers, reach, gap):
    """One row or column after a tip towards its first cell. A gap at that end lets the coin out, not the bars."""
    done, part = "", ""
    for cell in line + "|":
        if cell == "." or cell in movers:
            part += cell
            continue
        if gap and not done and part.lstrip(".")[:1] == "o":
            part = "." + part                                                  # the cell outside the slot
            part = part.replace(".", "", reach).ljust(len(part), ".")[1:]
        else:
            part = part.replace(".", "", reach).ljust(len(part), ".")
        done, part = done + part + cell, ""
    return done[:-1]


class Box:
    def __init__(self, rows):
        self.slot = [r for r, row in enumerate(rows) if row.endswith(">")][0]
        rows = [row.rstrip(">") for row in rows]
        self.w, self.h, self.start = len(rows[0]), len(rows), "".join(rows)
        self.bars = {}                                                         # letter: (across, lane, length)
        for letter in sorted(set(self.start) - set("o.")):
            at = [divmod(i, self.w) for i, c in enumerate(self.start) if c == letter]
            (r, c), n = at[0], len(at)
            across = n > 1 and at == [(r, c + k) for k in range(n)]
            if not across and (n < 2 or at != [(r + k, c) for k in range(n)]):
                raise ValueError(f"{letter} is not a straight bar")
            self.bars[letter] = across, r if across else c, n
        self.movers = ["".join(k for k, b in self.bars.items() if b[0] == across) + "o" for across in (True, False)]
        self.lines, self.seen = {}, {}

    def tip(self, pic, side, reach=99):
        """The picture after a tip that moves nothing further than reach cells. The coin is missing when it is out."""
        key = pic, side, reach
        if key in self.seen:
            return self.seen[key]
        flat, back = side in "LR", side in "RF"
        new = []
        for k, line in enumerate([pic[i:i + self.w] for i in range(0, len(pic), self.w)] if flat else
                                 [pic[i::self.w] for i in range(self.w)]):
            gap = side == "R" and k == self.slot
            name = line, side, reach, gap
            if name not in self.lines:
                out = slide(line[::-1] if back else line, self.movers[not flat], reach, gap)
                self.lines[name] = out[::-1] if back else out
            new.append(self.lines[name])
        self.seen[key] = out = "".join(new if flat else map("".join, zip(*new)))
        return out

    def explore(self, sources):
        """All positions that tips reach, and for each the fewest tips that free the coin. Dead ends have no number."""
        before, todo = {}, list(dict.fromkeys(sources))
        seen = set(todo)
        for pic in todo:
            for to in {self.tip(pic, s) for s in SIDES} if "o" in pic else ():
                before.setdefault(to, []).append(pic)
                if to not in seen:
                    seen.add(to)
                    todo.append(to)
        left = {pic: 0 for pic in todo if "o" not in pic}
        front = list(left)
        for to in front:
            for pic in before.get(to, ()):
                if pic not in left:
                    left[pic] = left[to] + 1
                    front.append(pic)
        return todo, left

    def full(self, habit):
        """The exact chance that full strokes free the coin. Four of five follow the habit, the fifth goes anywhere."""
        found = self.explore([self.start])[0]
        number = {pic: i for i, pic in enumerate(found)}
        to = [[number[self.tip(pic, s)] if "o" in pic else i for i, pic in enumerate(found)] for s in SIDES]
        past = [[float("o" not in pic) for pic in found]] * 4                  # for each side of the stroke before
        for _ in range(ROUND):
            a, b, c, d = new = [[after[i] for i in way] for after, way in zip(past, to)]
            fair = [(w + x + y + z) / 4 for w, x, y, z in zip(a, b, c, d)]
            if habit in (1, 2, 3):                                             # one way round, back and forth, other way
                past = [[.2 * f + .8 * x for f, x in zip(fair, new[(s + habit) % 4])] for s in range(4)]
            elif habit == "any":
                past = [fair] * 4
            else:                                                              # towards one corner
                past = [[.2 * f + .4 * (x + y) for f, x, y in zip(fair, *(new[SIDES.index(s)] for s in habit))]] * 4
        return sum(after[0] for after in past) / 4

    def short(self, habit, plays, dice):
        """The share of such shakes with strokes of random length that free the coin."""
        wins = 0
        for _ in range(plays):
            pic, side = self.start, int(dice.random() * 4)
            for _ in range(ROUND):
                if habit == "any" or dice.random() >= .8:
                    side = int(dice.random() * 4)
                elif habit in (1, 2, 3):
                    side = (side + habit) % 4
                else:
                    side = SIDES.index(habit[int(dice.random() * 2)])
                pic = self.tip(pic, SIDES[side], 1 + int(dice.random() * (self.w - 1)))
                if "o" not in pic:
                    wins += 1
                    break
        return wins / plays


class Places:
    """Sets of layings as long numbers, one bit for every way to put each bar on a place in its lane. A set of
    positions is a list of them: one for each cell the coin can lie on, and the last one for the coin in the hand."""

    def __init__(self, box):
        self.box, self.total, self.at = box, 1, {}
        for letter, (across, lane, n) in box.bars.items():
            size = (box.w if across else box.h) - n + 1
            self.at[letter] = self.total, size
            self.total *= size
        self.legal = (1 << self.total) - 1
        self.room = {(k, up): self.where(k, 1 - up, size - 1 - up) for k, (_, size) in self.at.items() for up in (0, 1)}
        bars = list(box.bars.items())
        for a, (across, lane, n) in bars:
            for b, (other, lane2, m) in bars:
                if across and not other:                                       # they meet where the lanes cross
                    self.legal &= ~(self.where(a, lane2 - n + 1, lane2) & self.where(b, lane - m + 1, lane))
                if across == other and lane == lane2 and box.start.index(a) < box.start.index(b):
                    for p in range(self.at[a][1]):
                        self.legal &= ~(self.where(a, p, p) & self.where(b, 0, p + n - 1))
        self.free = []                                                         # layings that leave a cell empty
        for cell in range(box.w * box.h):
            r, c = divmod(cell, box.w)
            covers = [self.where(k, (c if across else r) - n + 1, c if across else r)
                      for k, (across, lane, n) in bars if lane == (r if across else c)]
            self.free.append(self.legal)
            for s in covers:
                self.free[cell] &= ~s
        self.free.append(self.legal)
        self.hand, self.door = len(self.free) - 1, (box.slot + 1) * box.w - 1

    def where(self, letter, low, high):
        """All ways to lay the bars with this one on a place from low to high."""
        weight, size = self.at[letter]
        low, high, span = max(low, 0), min(high, size - 1), weight * size
        if high < low:
            return 0
        bits = (1 << (high - low + 1) * weight) - 1 << low * weight
        while span < self.total:
            bits |= bits << span
            span *= 2
        return bits & (1 << self.total) - 1

    def step(self, s, letter, up, cell):
        """What one bar reaches from a set with one step of one cell while the coin lies on a cell."""
        s &= self.room[letter, up]
        return (s << self.at[letter][0] if up else s >> self.at[letter][0]) & self.free[cell]

    def beside(self, cell, side):
        """The cell where the coin comes next, or None at a wall."""
        r, c = divmod(cell, self.box.w)
        if cell == self.hand:
            return self.door if side == "L" else None
        if side in "LR":
            return cell + (1 if side == "R" else -1) if 0 <= c + (1 if side == "R" else -1) < self.box.w else self.hand if (side, cell) == ("R", self.door) else None
        return cell + (self.box.w if side == "F" else -self.box.w) if 0 <= r + (1 if side == "F" else -1) < self.box.h else None

    def flood(self, sets):
        """Everything single steps of single pieces can reach. The coin may also leave by the slot and come back."""
        sets, todo = sets[:], [cell for cell, s in enumerate(sets) if s]
        for cell in todo:
            s, old = sets[cell], None
            while s != old:
                old = s
                for letter in self.at:
                    s |= self.step(s, letter, 0, cell) | self.step(s, letter, 1, cell)
            sets[cell] = s
            for side in SIDES:
                to = self.beside(cell, side)
                if to is not None and s & self.free[to] & ~sets[to]:
                    sets[to] |= s & self.free[to]
                    todo.append(to)
        return sets

    def tip(self, sets, side):
        """All of one direction slide until nothing can move. A coin in the hand stays there."""
        up, old, sets = int(side in "RF"), None, sets[:]
        bars = [k for k, b in self.box.bars.items() if b[0] == (side in "LR")]
        while sets != old:
            old = sets[:]
            for cell, s in enumerate(sets):
                still = None
                while s != still:
                    still = s
                    for letter in bars:
                        new, weight = self.step(s, letter, up, cell), self.at[letter][0]
                        s = s & ~(new >> weight if up else new << weight) | new
                sets[cell] = s
            for cell in range(self.hand) if up else range(self.hand - 1, -1, -1):
                to = self.beside(cell, side)
                if to is not None:
                    new = sets[cell] & self.free[to]
                    sets[cell] ^= new
                    sets[to] |= new
        return sets

    def only(self, pic):
        """The set of one picture."""
        n, sets = 0, [0] * len(self.free)
        for letter, (weight, _) in self.at.items():
            n += weight * (pic.index(letter) % self.box.w if self.box.bars[letter][0] else pic.index(letter) // self.box.w)
        sets[pic.index("o") if "o" in pic else self.hand] = 1 << n
        return sets

    def pictures(self, sets):
        """The members of a set as pictures."""
        w = self.box.w
        for coin, s in enumerate(sets):
            for byte in re.finditer(rb"[^\0]", s.to_bytes(self.total // 8 + 1, "little")):
                for n in (8 * byte.start() + bit for bit in range(8) if byte[0][0] >> bit & 1):
                    cells = ["."] * self.hand
                    for letter, (across, lane, k) in self.box.bars.items():
                        p = n // self.at[letter][0] % self.at[letter][1]
                        for c in range(p, p + k):
                            cells[lane * w + c if across else c * w + lane] = letter
                    if coin < self.hand:
                        cells[coin] = "o"
                    yield "".join(cells)


def reset(box):
    """Places that are left when the bars start anywhere. The first tip only brings them to whole cells."""
    bars = Places(box)
    sets = [0] * bars.hand + [bars.legal]
    for side in "BRFLBRF":
        sets = bars.tip(sets, side)
    return list(bars.pictures(sets))


def shape(pic):
    """A picture without the names of its bars."""
    return sorted(tuple(i for i, c in enumerate(pic) if c == k) for k in set(pic) - {"."})


def check(stored, dice=None):
    """All disagreements with one stored box, as sentences, and my own numbers."""
    try:
        box = Box(stored["start"])
    except ValueError as fault:
        return [str(fault)], {}
    found, left = box.explore([box.start])
    mine = {"tilts": left.get(box.start), "positions": len(found)}
    bad = [f"{mine[k]} {k}, stored {stored.get(k)}" for k in mine if mine[k] != stored.get(k)]
    parts = [sorted(n for across, _, n in box.bars.values() if across == way) for way in (False, True)]
    if [box.w, box.h, box.slot, *parts] != [7, 7, 6, [2, 2, 3, 4], [2, 2, 3, 4]]:
        bad.append("another floor, slot or set of bars")
    homes = reset(box)
    if len(homes) > 1:
        bad.append(f"{len(homes)} places are left after the reset")
    else:
        if shape(homes[0]) != shape("".join(stored["home"]).replace(">", "")):
            bad.append("the reset ends in another place than the stored home")
        pic, door = box.tip(homes[0], "L"), (box.slot + 1) * box.w - 1
        if pic[door] != ".":
            bad.append("the coin does not fit in after the reset")
        else:
            pic = pic[:door] + "o" + pic[door + 1:]
            for side in stored["end"]:
                pic = box.tip(pic, side)
            if stored["end"][:1] != "L" or pic != box.start:
                bad.append("home and end do not give the start")
    places = Places(box)
    every = places.flood(places.only(box.start))
    rest = list(places.pictures(places.tip(places.tip(every[:-1] + [0], "L"), "B")))
    freed = box.explore(rest)[1]
    dead = [pic for pic in rest if pic not in freed]
    mine["handled"] = sum(s.bit_count() for s in every)
    if dead:
        bad.append(f"{len(dead)} dead ends at rest from careless handling, such as {dead[0]}")
    limit, full = LIMITS.get(stored["level"], 1), {habit: box.full(habit) for habit in HABITS}
    worst = max(HABITS, key=full.get)
    mine["fair"], mine["full"] = full["any"], full[worst]
    if full[worst] > limit:
        bad.append(f"{full[worst]:.1%} for blind shaking {worst} with full strokes")
    if dice:
        # The worst habit of a short trial is played again with fresh dice.
        worst = max(HABITS, key=lambda habit: box.short(habit, 200, dice))
        mine["short"] = share = box.short(worst, 2000, dice)
        if share - 3 * (share * (1 - share) / 2000) ** .5 > limit:
            bad.append(f"{share:.1%} for blind shaking {worst} with short strokes")
    return bad, mine


def main():
    wrong = False
    for stored, faults in BROKEN:
        bad = check(stored, random.Random(1))[0]
        print("A box that must be refused", "gives other faults: " + "; ".join(bad) if bad != faults else "is refused")
        wrong |= bad != faults
    path = ([a for a in sys.argv[1:] if a != "all"] + [os.path.join(os.path.dirname(os.path.abspath(__file__)), "boxes.json")])[0]
    if path != "-" and not os.path.exists(path):
        print("No boxes are stored")
        return int(wrong)
    with sys.stdin if path == "-" else open(path, encoding="utf-8") as file:
        boxes = json.load(file)
    dice, levels, starts = random.Random(2), {}, set()
    for number, stored in enumerate(boxes, 1):
        mine = levels.setdefault(stored["level"], [])
        bad, numbers = check(stored, dice if "all" in sys.argv or len(mine) < 3 else None)
        mine.append(numbers)
        if tuple(stored["start"]) in starts:
            bad.append("stored twice")
        starts.add(tuple(stored["start"]))
        for fault in bad:
            print(f"DISAGREES: box {number}, level {stored['level']}: {fault}")
        wrong |= bool(bad)
    for level, mine in sorted(levels.items()):
        def span(key, form="{:,}"):
            values = [m[key] for m in mine if key in m]
            return f"{form.format(min(values))} to {form.format(max(values))}"
        print(f"Level {level}: {len(mine)} boxes, {span('tilts')} tips, {span('positions')} positions by tips and {span('handled')} by any",
              f"handling. Blind shaking frees the coin in {span('fair', '{:.1%}')} when it is fair, in {span('full', '{:.1%}')} with the",
              f"best habit and full strokes, in {span('short', '{:.1%}')} with short ones")
    return int(wrong)


if __name__ == "__main__":
    sys.exit(main())

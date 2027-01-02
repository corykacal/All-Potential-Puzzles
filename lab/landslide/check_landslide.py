# STILL MISSING: no boxes are stored yet. Until then only the box that must be refused is checked.
"""Second opinion on Landslide boxes, from a solver that shares nothing with the generator.

    py -3 -B lab/landslide/check_landslide.py

A box is a picture: one letter for each bar, o for the coin, dots for free cells and > after the row of the
slot. A tip sends the coin and all bars of that direction to one side at once. In a picture that is simple:
between two standing bars the letters keep their order and the free cells go to the other end.

Checked for every box:
- the fewest tips that free the coin, and how many positions tips can reach
- every position that any handling can reach, counted one single step of one piece at a time:
  tips free the coin from all of them
- the reset: with the coin in the hand, tips left, back, right, front, twice round, bring the bars from every
  legal laying to one place
- how often sixteen kinds of blind shaking free the coin within 150 strokes

A bar left between two cells adds nothing. Rounding every place down gives a position that single steps reach,
and after one tip to the left and one to the back everything lies on whole cells again.
"""
import random, re, sys

SIDES, ROUND = "LBRF", 150
REFUSE = "...AAA .BBC.. ...C.. ..DEEF .GD..F .GHHoF>"            # blind shaking opens this one too often


def slide(line, movers, reach, gap):
    """One row or column after a tip towards its first cell. A gap at that end lets the coin out, not the bars."""
    done, part = "", ""
    for cell in line + "|":
        if cell == "." or cell in movers:
            part += cell
            continue
        if gap and not done and part.lstrip(".")[:1] == "o":
            part = "." + part                                                  # the cell outside the slot
            new = part.replace(".", "", reach).ljust(len(part), ".")
            if new[0] == "o":
                return None
            part = new[1:]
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
        """The picture after a tip that moves nothing further than reach cells. None when the coin is out."""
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
                self.lines[name] = out and (out[::-1] if back else out)
            new.append(self.lines[name])
        self.seen[key] = out = None if None in new else "".join(new if flat else map("".join, zip(*new)))
        return out

    def explore(self, sources):
        """All positions that tips reach, each with the fewest tips that still free the coin. Dead ends are missing."""
        after, before, todo = {}, {}, list(sources)
        for pic in todo:
            if pic not in after:
                after[pic] = [self.tip(pic, s) for s in SIDES]
                for to in after[pic]:
                    before.setdefault(to, []).append(pic)
                    if to:
                        todo.append(to)
        left, front = {None: 0}, [None]
        for to in front:
            for pic in before.get(to, ()):
                if pic not in left:
                    left[pic] = left[to] + 1
                    front.append(pic)
        return after, left

    def shortest(self, after, left):
        pic, word = self.start, ""
        while pic:
            side = next(k for k in range(4) if left.get(after[pic][k], 1e9) == left[pic] - 1)
            pic, word = after[pic][side], word + SIDES[side]
        return word

    def shake(self, habit, short, plays, dice):
        """Share of blind shakes that free the coin. Four strokes of five follow the habit, the fifth goes anywhere."""
        wins = 0
        for _ in range(plays):
            pic, side = self.start, int(dice.random() * 4)
            for _ in range(ROUND):
                free = dice.random() >= .8
                if free or habit == "any":
                    side = int(dice.random() * 4)
                elif habit in (1, 2, 3):                                       # one way round, back and forth, other way
                    side = (side + habit) % 4
                else:                                                          # towards one corner
                    side = SIDES.index(habit[int(dice.random() * 2)])
                pic = self.tip(pic, SIDES[side], 1 + int(dice.random() * (self.w - 1)) if short else 99)
                if not pic:
                    wins += 1
                    break
        return wins / plays


class Places:
    """Sets of positions as long numbers: one bit for every way to put each piece on a cell of its lane."""

    def __init__(self, box, coin):
        self.box, self.total, self.moves = box, 1, {True: [], False: []}
        self.at = {}
        for letter, (across, lane, n) in box.bars.items():
            self.at[letter] = self.counter(across, (box.w if across else box.h) - n + 1)
        if coin:
            self.at["x"], self.at["y"] = self.counter(True, box.w), self.counter(False, box.h)
        self.all = (1 << self.total) - 1
        self.legal = self.all
        bars = list(box.bars.items())
        for a, (across, lane, n) in bars:
            for b, (other, lane2, m) in bars:
                if across and not other:                                       # they meet where the lanes cross
                    self.legal &= ~(self.where(a, lane2 - n + 1, lane2) & self.where(b, lane - m + 1, lane))
                if across == other and lane == lane2 and box.start.index(a) < box.start.index(b):
                    for p in range(self.at[a][1]):
                        self.legal &= ~(self.where(a, p, p) & self.where(b, 0, p + n - 1))
            if coin:
                along, beside = "xy" if across else "yx"
                for p in range(self.at[a][1]):
                    self.legal &= ~(self.where(a, p, p) & self.where(beside, lane, lane) & self.where(along, p, p + n - 1))
        self.room = {(w, up): self.reads(w, r, 0, r - 2) if up else self.reads(w, r, 1, r - 1)
                     for side in self.moves.values() for w, r in side for up in (False, True)}

    def counter(self, across, size):
        self.moves[across].append((self.total, size))
        self.total *= size
        return self.moves[across][-1]

    def reads(self, weight, size, low, high):
        """All positions in which one counter reads low to high."""
        low, high, span = max(low, 0), min(high, size - 1), weight * size
        if high < low:
            return 0
        bits = (1 << (high - low + 1) * weight) - 1 << low * weight
        while span < self.total:
            bits |= bits << span
            span *= 2
        return bits & self.all

    def where(self, name, low, high):
        return self.reads(*self.at[name], low, high)

    def step(self, s, weight, up):
        """Everything one piece can reach with one step of one cell."""
        s &= self.room[weight, up]
        return (s << weight if up else s >> weight) & self.legal

    def flood(self, s):
        """Everything single steps can reach."""
        old = None
        while s != old:
            old = s
            for weight, _ in self.moves[True] + self.moves[False]:
                s |= self.step(s, weight, True)
                s |= self.step(s, weight, False)
        return s

    def tip(self, s, side):
        """All of one direction slide until nothing can move."""
        up, old = side in "RF", None
        while s != old:
            old = s
            for weight, _ in self.moves[side in "LR"]:
                new = self.step(s, weight, up)
                s = s & ~(new >> weight if up else new << weight) | new
        return s

    def number(self, pic):
        n = 0
        for name, (weight, _) in self.at.items():
            i = pic.index("o" if name in "xy" else name)
            across = name == "x" or name != "y" and self.box.bars[name][0]
            n += weight * (i % self.box.w if across else i // self.box.w)
        return n

    def pictures(self, s):
        """The members of a set as pictures."""
        w = self.box.w
        for byte in re.finditer(rb"[^\0]", s.to_bytes(self.total // 8 + 1, "little")):
            for bit in range(8):
                if byte[0][0] >> bit & 1:
                    n, cells = 8 * byte.start() + bit, ["."] * len(self.box.start)
                    at = {name: n // weight % size for name, (weight, size) in self.at.items()}
                    for letter, (across, lane, k) in self.box.bars.items():
                        for c in range(k):
                            cells[lane * w + at[letter] + c if across else (at[letter] + c) * w + lane] = letter
                    if "x" in at:
                        cells[at["y"] * w + at["x"]] = "o"
                    yield "".join(cells)


def reset(box):
    """Places that are left when the bars start anywhere. The first tip only brings them to whole cells."""
    bars = Places(box, False)
    s = bars.legal
    for side in "BRFLBRF":
        s = bars.tip(s, side)
    return list(bars.pictures(s))


def study(box, plays, dice):
    """What the checker finds out about one box by itself."""
    after, left = box.explore([box.start])
    places = Places(box, True)
    every = places.flood(1 << places.number(box.start))
    rest = list(places.pictures(places.tip(places.tip(every, "L"), "B")))
    _, out = box.explore(rest)
    habits = ["any", 1, 2, 3, "LB", "LF", "RB", "RF"]
    return {"tips": left.get(box.start), "word": box.shortest(after, left) if box.start in left else None, "positions": len(after),
            "handled": every.bit_count(), "rest": len(rest), "dead": [p for p in rest if p not in out], "homes": reset(box),
            "shaken": [box.shake(h, short, plays, dice) for short in (False, True) for h in habits]}


def main():
    box = Box(REFUSE.split())
    found = study(box, 1000, random.Random(1))
    print({k: v if k not in ("dead", "homes") else len(v) for k, v in found.items()})
    return 0 if max(found["shaken"]) > .05 else 1


if __name__ == "__main__":
    sys.exit(main())

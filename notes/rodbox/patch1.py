# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys
p = sys.argv[1]
s = open(p, encoding="utf-8").read()
def swap(old, new):
    global s
    assert s.count(old) == 1, (s.count(old), old[:60])
    s = s.replace(old, new)

swap('''EXAMPLE = ["1 in or 2 out or 3 in"]''',
'''# No three rules on four pieces give a longer shortest solution (LONGEST in lab/rule_puzzles.py).
EXAMPLE = ["1 in or 2 out", "1 out or 2 in or 3 out", "3 in or 4 out"]''')

swap('''def wrong_ways_in(box, name):''',
'''def arrange(box, position):
    """One legal arrangement with this position of the plates: the shift of every part."""
    used, shift = 0, {}
    for name, spots in stand(box).items():
        if name.startswith("plate"):
            d = (0, int(position[int(name[6:]) - 1]), 0)
        else:
            d = next(d for d in spots if not spots[d] & used)
        used |= spots[d]
        shift[name] = d
    return shift


def wrong_ways_in(box, name):''')

swap('''    def copy(self):
        twin = object.__new__(Solid)
        twin.at, twin.full = [list(p) for p in self.at], self.full.copy()
        return twin
''',
'''    def moved(self, step=(0, 0, 0)):
        """A copy that is moved by a step in micrometres."""
        twin = object.__new__(Solid)
        twin.at, twin.full = [[v + d for v in p] for p, d in zip(self.at, step)], self.full.copy()
        return twin
''')
swap("        twin = self.copy()\n        for v in (low, high):", "        twin = self.moved()\n        for v in (low, high):")
swap("        rod, y, w = whole.copy(), (front - 2) * c + t, c // 6", "        rod, y, w = whole.moved(), (front - 2) * c + t, c // 6")

swap('''    """The pieces to print in the order in which they come out: name -> solid. Sizes in mm.
''', '''    """The pieces to print in the order in which they come out: name -> solid. Sizes in mm.

    Also returns the whole parts: name -> (solid, names of its pieces).
''')
swap("bars, tops, bases, rods, wholes = {}, {}, {}, {}, [(walls, [tray, frame])]",
     'bars, tops, bases, rods, wholes = {}, {}, {}, {}, {"walls": (walls, ["tray", "frame"])}')
swap('''        # two tongues in every lane hold the halves together: one on each half, both in front
        for a in range(6 * c, 8 * m * c, 8 * c):
            b, cut, tongue = a + c, (y, y + h + j), (y + t, y + h)
            base.fill(((a, b), cut, (0, c)), False)
            top.fill(((a + t, b - j), tongue, (j, c)), True)
            top.fill(((b, b + c), cut, (c, 2 * c)), False)
            base.fill(((b + j, b + c - t), tongue, (c, 2 * c - j)), True)
        bars[f"bar_{i + 1}"], tops[f"plate_{i + 1}_top"], bases[f"plate_{i + 1}_base"] = bar, top, base
        wholes.append((whole, [bar, top, base]))''',
'''        # two tongues in every lane make the halves slide together: one on each half, both in front
        for a in range(6 * c, 8 * m * c, 8 * c):
            b, cut, tongue = a + c, (y, y + h + j), (y + t, y + h)
            base.fill(((a, b), cut, (c - h, c)), False)
            top.fill(((a + t, b - j), tongue, (c - h + j, c)), True)
            top.fill(((b, b + c), cut, (c, c + h)), False)
            base.fill(((b + j, b + c - t), tongue, (c, c + h - j)), True)
        names = f"bar_{i + 1}", f"plate_{i + 1}_top", f"plate_{i + 1}_base"
        bars[names[0]], tops[names[1]], bases[names[2]] = bar, top, base
        wholes[f"plate {i + 1}"] = whole, names''')
swap('''        rods[f"rod_{r + 1}"] = rod
        wholes.append((whole, [rod]))''', '''        rods[f"rod_{r + 1}"] = rod
        wholes[f"rod {r + 1}"] = whole, [f"rod_{r + 1}"]''')

swap('''    for whole, its in wholes:
        inside(whole, its)
    order = list(pieces.values())
    if not all(can_lift(a, b) for a, b in combinations(order, 2)):
        raise ValueError("The pieces cannot be lifted out one after the other.")
    print("Every piece lies in its cells. All pieces can be put in from above, in this order from the last line up:")
''', '''    start, c = {"walls": (0, 0, 0), **arrange(box, way[0])}, round(cell * 1000)
    order = dict(pieces)
    for part, (whole, names) in wholes.items():
        inside(whole, [pieces[name] for name in names])
        order.update((name, pieces[name].moved([v * c for v in start[part]])) for name in names)
    if not all(can_lift(a, b) for a, b in combinations(order.values(), 2)):
        raise ValueError("The pieces cannot be lifted out one after the other.")
    print(f"Every piece lies in its cells. Put the pieces in from above, with the plates at {show(way[0])}:")
    print("first the last line of this table, then line by line upward.")
''')
open(p, "w", encoding="utf-8", newline="\n").write(s)

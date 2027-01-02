# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
from pathlib import Path
p = Path("lab/ball_card.py"); t = p.read_text(encoding="utf-8")
a = t.index("        for part, group in enumerate((tray, card, lid)):\n            for p in group:\n                for i in range(max(math.ceil((p[0] - r) / e), 0)")
z = t.index("        below, _, _ = rooms.lanes()\n", a)
t = t[:a] + '''        for part, group in enumerate((tray, card, lid)):
            for p in group:
                js = range(max(math.ceil((p[2] - r) / e), 0), min(math.floor((p[3] + r) / e) + 1, ny))
                known = {}
                for i in range(max(math.ceil((p[0] - r) / e), 0), min(math.floor((p[1] + r) / e) + 1, nx)):
                    dx = max(p[0] - i * e, i * e - p[1], 0)
                    at = None if p[7] else known.get(dx)
                    if at is None:
                        at = [(j, *z) for j in js for z in [blocked(p, i * e, i * e, j * e, j * e, r)] if z]
                        known[dx] = at
                    for j, lo, hi in at:
                        c = i * ny + j
                        if part == 0:
                            if hi > low[c]:
                                low[c] = hi
                        elif part == 1:
                            if hi > top[c]:
                                top[c] = hi
                            if lo < under[c]:
                                under[c] = lo
                        elif lo < roof[c]:
                            roof[c] = lo
''' + t[z:]
old = '''s.lane[k] = "start" if x > b.xr and y < b.y(0) else name[rooms.at(x, y, z)]'''
assert t.count(old) == 1
t = t.replace(old, '''s.lane[k] = "start" if x > b.xr and y < b.y(0) + r and z > b.sill else name[rooms.at(x, y, z)]''')
p.write_text(t, encoding="utf-8", newline="\n")

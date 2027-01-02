# Still missing: nothing is measured with this yet.
"""Does a real box do what the rules of Landslide say? Rigid bodies with friction, in the sizes of landslide-mesh.js.

    py -3 -B lab/landslide/tip_sim.py one --mu 0.4 --tilt 50        one solution, tip by tip
    py -3 -B lab/landslide/tip_sim.py table --tilt 30,40,50 --boxes 0,4,9    how often tips and whole solutions work

Needs MuJoCo (pip install mujoco). Lengths are millimetres, masses grams, times seconds.

The box stands still and gravity turns, together with the forces that a turning box adds (pull away from the axis,
speeding up, sideways push on moving parts). That is the same motion seen from inside the box. The axis lies in the
floor at the low edge. Each tip goes smoothly from level to the full tilt, waits until nothing moves, and goes back.

Shapes: a bar is a wide body with round corners over a narrower keel with tapered ends, which runs between square posts
with round corners. Two shapes in the plane touch at a corner of one of them, so every corner is an upright capsule and
every side is a block. Left out: windows of the lid, sloping door shoulders, the step into the cup, bending, warping and
the ridges of a print. Sticking and sliding friction are the same number.
"""
import argparse, itertools, math, random
import mujoco
import numpy as np

P, POST, ROUND, WALL, G = 33.5, 8.0, .8, 3.6, 9810.0
FLOOR, POSTTOP, BODY, TOP, LID = 2.4, 5.4, 5.8, 11.4, 11.9                      # heights, as in landslide-mesh.js
SIDES = "LRBF"
DOWN = {"L": (-1, 0), "R": (1, 0), "B": (0, 1), "F": (0, -1)}
NEAR = 2.0                                                                   # mm that a bar may lie off its cell

# Boxes of the website in their start positions, easy to hard: picture and fewest tips.
BOXES = [(".AAABC/..DDBC/E....F/E....F/E....o/..GGHH>", 4), ("ABBCC./ADD.../E...FG/E...FG/o....G/HHH...>", 6),
         ("A.BBCC/A...DD/E...FG/E...FG/....oG/.HHH..>", 7), ("..AABB/....CC/D...../D...EF/G...EF/GHHHoF>", 8),
         (".AAABC/..DDBC/E...oC/E...../F...../F.GGHH>", 10), ("AAA.../.BB.../....CD/...ECD/F..EoD/F.GGHH>", 11),
         ("ABCCDE/AB..DE/.....E/...FFo/....GG/...HHH>", 12), ("AABBCD/EE..CD/Fo...G/F....G/F...../.HHH..>", 13),
         ("...AAA/....BB/....../C..D.E/C.oDFE/GGHHFE>", 15), ("....../ABBBCC/A...../D...EE/D...FG/DHHoFG>", 17)]


class Rules:
    """The rules, written down once more: pieces are (across, lane, length), the coin is piece 0."""

    def __init__(self, picture):
        rows = picture.split("/")
        self.slot = next(r for r, row in enumerate(rows) if row.endswith(">"))
        rows = [row.rstrip(">") for row in rows]
        self.w, self.h, at = len(rows[0]), len(rows), {}
        for y, row in enumerate(rows):
            for x, c in enumerate(row):
                if c != ".":
                    at.setdefault(c, []).append((x, y))
        names = ["o"] + sorted(set(at) - {"o"})
        self.pieces = [(len(at[n]) > 1 and at[n][0][1] == at[n][1][1], len(at[n])) for n in names]
        self.start = tuple(at[n][0] for n in names)
        self.names = ["coin"] + names[1:]

    def tip(self, state, side):
        """Places after a clean tip. None as the place of the coin means that it is out."""
        flat, up = side in "LR", side in "RF"
        size, used = self.w if flat else self.h, set()
        order, out = [], list(state)
        for i, ((across, n), (x, y)) in enumerate(zip(self.pieces, state)):
            if i and across != flat:
                used |= {(x, y + k) if flat else (x + k, y) for k in range(n)}
            else:
                order.append((-(x if flat else y) if up else (x if flat else y), i))
        for _, i in sorted(order):
            (x, y), n, step = state[i], self.pieces[i][1], 1 if up else -1
            while True:
                front = (x if flat else y) + (n if up else -1)
                if not 0 <= front < size or ((front, y) if flat else (x, front)) in used:
                    break
                x, y = (x + step, y) if flat else (x, y + step)
            if i == 0 and side == "R" and y == self.slot and x == self.w - 1:
                out[0] = None
                continue
            out[i] = x, y
            used |= {(x + k, y) if flat else (x, y + k) for k in range(n)}
        return tuple(out)

    def solve(self):
        """A shortest solution."""
        before, todo = {self.start: None}, [self.start]
        for s in todo:
            for side in SIDES:
                to = self.tip(s, side)
                if to not in before:
                    before[to] = s, side
                    todo.append(to)
                    if to[0] is None:
                        word = ""
                        while before[to]:
                            to, side = before[to]
                            word = side + word
                        return word


def box_xml(rules, mu, gap, bounce, step, lead=(2.8, 1.2), square=0, slow=.1):
    """The box and its pieces as a MuJoCo model. Bits say which shapes may meet, so that no useless pair is tested.
    lead: length and depth of the taper of a keel. square: bevel of a square coin, 0 for the round one."""
    w, h, X, Y = rules.w, rules.h, rules.w * P / 2, rules.h * P / 2
    b, k, out = P / 2 - gap - .05, (P - POST) / 2 - gap, []
    add = lambda kind, size, x, y, z, ct=0, ca=0, more="": (
        f'<geom type="{kind}" size="{" ".join(f"{s:.5f}" for s in size)}" pos="{x:.5f} {y:.5f} {z:.5f}" contype="{ct}" conaffinity="{ca}" {more}/>')
    out.append(add("plane", (0, 0, 1), 0, 0, FLOOR, 0, 0, 'name="floor"'))
    out.append(add("plane", (0, 0, 1), 0, 0, LID, 0, 0, 'name="lid" zaxis="0 0 -1"'))
    for x, y, a, ca in ((-X, 0, "1 0 0", 8), (0, Y, "0 -1 0", 8), (0, -Y, "0 1 0", 8), (X, 0, "-1 0 0", 32),
                        (X + WALL + P / 2 + .25 + P / 2, 0, "-1 0 0", 8)):
        out.append(add("plane", (0, 0, 1), x, y, 0, 0, ca, f'zaxis="{a}"'))
    door = Y - (rules.slot + .5) * P
    for lo, hi in ((-Y - 9, door - P / 2), (door + P / 2, Y + 9)):           # right wall beside the slot, for the coin
        if hi - lo > 9.5:
            out.append(add("box", (5, (hi - lo) / 2, 4), X + 5, (hi + lo) / 2, 9, 0, 8))
    for s in (1, -1):                                                        # the lane through the wall
        out.append(add("box", (25, 2, 1.5), X + 25, door + s * (P / 2 - 2), 3.9, 4))
    mid, half = (FLOOR + POSTTOP) / 2, (POSTTOP - FLOOR) / 2
    for i in range(w + 1):
        for j in range(h + 1):
            x, y, r = i * P - X, j * P - Y, POST / 2
            for u, v in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
                out.append(add("capsule", (ROUND, half - .2), x + u * (r - ROUND), y + v * (r - ROUND), mid, 2))
            out += [add("box", (r, r - ROUND, half), x, y, mid, 4), add("box", (r - ROUND, r, half), x, y, mid, 4)]
    density = .00124
    for i, ((across, n), (cx, cy)) in enumerate(zip(rules.pieces, rules.start)):
        L, high = n * P - .4, TOP - BODY
        x, y = (cx + .5) * P - X, Y - (cy + .5) * P
        if i:
            x, y = (x + (n - 1) / 2 * P, y) if across else (x, y - (n - 1) / 2 * P)
            areas = L * 2 * b, (L - .4) * 2 * k
        else:
            L, areas = 2 * b, (math.pi * b * b, math.pi * k * k)
        up, low = density * areas[0] * high, density * areas[1] * (BODY - FLOOR)
        m, z = up + low, (up * (BODY + TOP) / 2 + low * (FLOOR + BODY) / 2) / (up + low)
        tall, wide = (TOP - FLOOR) ** 2, 4 * b * b
        I = ((wide + tall) * m / 12, (L * L + tall) * m / 12, (L * L + wide) * m / 12) if i else (m * (b * b / 4 + tall / 12),) * 2 + (m * b * b / 2,)
        turn = "0" if across or not i else "90"
        out.append(f'<body name="p{i}" pos="{x:.5f} {y:.5f} {z:.5f}" euler="0 0 {turn}"><freejoint/>'
                   f'<inertial pos="0 0 0" mass="{m:.6f}" diaginertia="{I[0]:.5f} {I[1]:.5f} {I[2]:.5f}"/>')
        c, t, keel = (BODY + TOP) / 2 - z, high / 2, (FLOOR + .4 + BODY) / 2 - z
        if i:
            e, s, q = L / 2 - .2, L / 2 - .2 - lead[0], 3.0
            out.append(add("box", (e - 3, 10.5, 1), 0, 0, FLOOR + 1 - z, 0, 0, f'name="sole{i}"'))
            out.append(add("box", (L / 2 - q, b, t), 0, 0, c, 0, 8, f'name="top{i}"'))
            out.append(add("box", (L / 2, b - q, t), 0, 0, c, 0, 8))
            out.append(add("box", (s, k, 1.5), 0, 0, keel, 0, 2))
            slant, long = math.atan2(lead[1], lead[0]), math.hypot(*lead) / 2
            for u in (1, -1):
                for v in (1, -1):
                    out.append(add("capsule", (q, t - .5), u * (L / 2 - q), v * (b - q), c, 8 | 16 | 32, 16))
                    out.append(add("capsule", (.3, 1.2), u * (s - .3), v * (k - .3), keel, 0, 4))
                    if lead[1]:
                        out.append(add("box", (long, .5, 1.5), u * (e - lead[0] / 2 - .5 * math.sin(slant)),
                                       v * (k - lead[1] / 2 - .5 * math.cos(slant)), keel, 0, 2, f'euler="0 0 {-u * v * math.degrees(slant):.4f}"'))
        else:
            out.append(add("cylinder", (k - .8, 1), 0, 0, FLOOR + 1 - z, 0, 0, 'name="sole0"'))
            out.append(add("cylinder", (b, t), 0, 0, c, 0, 0, 'name="top0"'))
            if square:
                q, f = 3.0, square
                out += [add("box", (b - q, b, t), 0, 0, c, 0, 8), add("box", (b, b - q, t), 0, 0, c, 0, 8)]
                out += [add("box", (k - f, k, 1.5), 0, 0, keel, 0, 2), add("box", (k, k - f, 1.5), 0, 0, keel, 0, 2)]
                for u in (1, -1):
                    for v in (1, -1):
                        out.append(add("capsule", (q, t - .5), u * (b - q), v * (b - q), c, 8 | 16, 16))
                        out.append(add("box", (f * .7071, .5, 1.5), u * (k - f / 2 - .3536), v * (k - f / 2 - .3536), keel, 0, 2, f'euler="0 0 {-45 * u * v}"'))
                        out += [add("capsule", (.3, 1.2), u * (k - .3 - f * g), v * (k - .3 - f * (1 - g)), keel, 0, 4) for g in (0, 1)]
            else:
                out.append(add("capsule", (b, 1), 0, 0, c, 8 | 16, 16))
                out.append(add("capsule", (k, 1.2), 0, 0, keel, 0, 2 | 4))
        out.append("</body>")
    damp = 1 if bounce <= 0 else -math.log(bounce) / math.hypot(math.pi, math.log(bounce))
    # A sliding contact of MuJoCo is pushed apart by friction * speed * time constant, and a fast bar would then rattle between
    # floor and lid and brake too hard. So friction on floor and lid gets a slow time constant of its own.
    pairs = "".join(f'<pair geom1="{g}{i}" geom2="{f}" condim="3" friction="{mu} {mu} 0 0 0" solref="{2 * step} {damp:.4f}" '
                    f'solreffriction="{slow} 1" solimp="0.95 0.99 0.02"/>' for i in range(len(rules.pieces)) for g, f in (("sole", "floor"), ("top", "lid")))
    return (f'<mujoco><compiler angle="degree" autolimits="true"/><option timestep="{step}" cone="elliptic" impratio="20" solver="Newton" '
            f'iterations="60" tolerance="1e-9"/><size memory="40M"/><default><geom condim="3" friction="{mu} 0 0" '
            f'solref="{2 * step} {damp:.4f}" solimp="0.95 0.99 0.02" mass="0"/></default><worldbody>{"".join(out)}</worldbody><contact>{pairs}</contact></mujoco>')


class Sim:
    def __init__(self, picture, mu=.4, gap=.35, bounce=0, seed=1, scatter=.2, step=.0005, **shape):
        self.rules = r = Rules(picture)
        self.model = m = mujoco.MjModel.from_xml_string(box_xml(r, mu, gap, bounce, step, **shape))
        self.data, self.dt, self.n = mujoco.MjData(m), step, len(r.pieces)
        self.mass, self.inertia = m.body_mass[1:].copy(), m.body_inertia[1:].copy()
        self.dice, self.slack, self.home = random.Random(seed), min(scatter, gap * .9), self.data.qpos.copy()
        self.lay(r.start)

    def lay(self, state):
        """Put the pieces where the rules have them, each a little aside within its slack."""
        q = self.data.qpos
        q[:], self.data.qvel[:] = self.home, 0
        for i, (a, b) in enumerate(zip(state, self.rules.start)):
            q[7 * i] += (a[0] - b[0]) * P + self.dice.uniform(-self.slack, self.slack)
            q[7 * i + 1] -= (a[1] - b[1]) * P + self.dice.uniform(-self.slack, self.slack)
        self.model.opt.gravity[:] = 0, 0, -G
        mujoco.mj_forward(self.model, self.data)

    def tip(self, side, tilt=50, off=0, rise=.5, hold=.1, most=2.0, back=.3, watch=None):
        """One tip. side is a letter, or an angle in degrees counted from the right. Returns the seconds held."""
        if isinstance(side, str):
            dx, dy = DOWN[side]
            way = math.atan2(dy, dx) + math.radians(off)
        else:
            way = math.radians(side + off)
        d = np.array([math.cos(way), math.sin(way), 0.0])
        axis = np.array([d[1] * -1, d[0], 0.0])                              # d x (0, 0, -1)
        edge = d * (abs(d[0]) * self.rules.w + abs(d[1]) * self.rules.h) * P / 2
        full, t, still, phase = math.radians(tilt), 0.0, 0.0, 0
        while True:
            if phase == 0:
                u, T = min(t / rise, 1), rise
            elif phase == 2:
                u, T = 1 - min(t / back, 1), back
            else:
                u, T = 1, 1e9
            # The smoothest way from rest to rest: 10 u^3 - 15 u^4 + 6 u^5.
            th = full * u ** 3 * (10 - 15 * u + 6 * u * u)
            sign = -1 if phase == 2 else 1
            w = sign * full * 30 * (u * (1 - u)) ** 2 / T
            a = full * 60 * u * (1 - u) * (1 - 2 * u) / T ** 2
            self.step(th, w * axis, a * axis, d, edge)
            if watch:
                watch(self)
            t += self.dt
            if phase == 0 and t >= rise:
                phase, t = 1, 0.0
            elif phase == 1:
                slow = np.abs(self.data.qvel.reshape(-1, 6)[:, :2]).max() < 2
                still = still + self.dt if slow else 0
                if still >= hold or t >= most:
                    held, phase, t = t, 2, 0.0
            elif phase == 2 and t >= back:
                break
        self.data.qvel[:] = 0
        return held

    def step(self, th, w, a, d, edge):
        m, D = self.model, self.data
        m.opt.gravity[:] = G * math.sin(th) * d[0], G * math.sin(th) * d[1], -G * math.cos(th)
        r, v = D.xipos[1:] - edge, D.qvel.reshape(-1, 6)[:, :3]
        D.xfrc_applied[1:, :3] = -self.mass[:, None] * (cross(a, r) + cross(w, cross(w, r)) + 2 * cross(w, v))
        for i in range(self.n):                                              # the turning box also turns the pieces
            R = D.ximat[i + 1].reshape(3, 3)
            D.xfrc_applied[i + 1, 3:] = -R @ (self.inertia[i] * (R.T @ a))
        mujoco.mj_step(m, D)

    def places(self):
        """First cell of each piece with fractions, None for a coin that has left."""
        r, out = self.rules, []
        for i, (across, n) in enumerate(r.pieces):
            x, y = self.data.qpos[7 * i:7 * i + 2]
            cx, cy = (x + r.w * P / 2) / P - .5, (r.h * P / 2 - y) / P - .5
            out.append((cx - (n - 1) / 2 * across, cy - (n - 1) / 2 * (not across and i > 0)))
        if out[0][0] > r.w - .5:
            out[0] = None
        return out

    def misses(self, want):
        """Pieces that do not lie where the rules want them, with the distance in millimetres. Empty means right."""
        out = {}
        for name, a, b in zip(self.rules.names, self.places(), want):
            if a is None or b is None:
                miss = 0 if a == b else P
            else:
                miss = max(abs(a[0] - b[0]), abs(a[1] - b[1])) * P
            if miss > NEAR:
                out[name] = round(miss, 1)
        return out


def cross(a, b):
    a, b = np.broadcast_arrays(a, b)
    return np.stack([a[..., 1] * b[..., 2] - a[..., 2] * b[..., 1], a[..., 2] * b[..., 0] - a[..., 0] * b[..., 2],
                     a[..., 0] * b[..., 1] - a[..., 1] * b[..., 0]], -1)


def play(picture, word=None, off=0, seed=1, tell=None, tipping={}, **made):
    """Follow a solution. off is the largest error of direction, drawn anew for each tip. After a tip that ends wrong the
    pieces are laid right again, so that every tip of the solution is tried. Returns one list of misses for each tip."""
    s, dice = Sim(picture, seed=seed, **made), random.Random(seed + 99)
    state, out = s.rules.start, []
    for k, side in enumerate(word or s.rules.solve()):
        want, aside = s.rules.tip(state, side), dice.uniform(-off, off)
        held = s.tip(side, off=aside, **tipping)
        miss = s.misses(want)
        out.append(miss)
        if tell:
            tell(k, side, aside, held, miss, s)
        state = want
        if want[0] is None:
            break
        if miss:
            s.lay(state)
    return out


def main():
    ask = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ask.add_argument("what", choices=["one", "table"])
    for name, value, text in (("mu", "0.4", "friction"), ("tilt", "50", "degrees"), ("gap", "0.35", "mm on each side"), ("rise", "0.5", "seconds to the full tilt"),
                              ("off", "0", "largest error of direction in degrees"), ("bounce", "0", "share of the speed kept at a stop"), ("square", "0", "bevel of a square coin"),
                              ("step", "0.0005", "time step")):
        ask.add_argument("--" + name, default=value, help=text + ", a list with commas for a table")
    ask.add_argument("--boxes", default="4", help="numbers from BOXES")
    ask.add_argument("--seeds", default="1")
    a = ask.parse_args()
    lists = [[float(v) for v in getattr(a, n).split(",")] for n in ("mu", "tilt", "gap", "rise", "off", "bounce", "square", "step")]
    tries = [(int(b), int(s)) for s in a.seeds.split(",") for b in a.boxes.split(",")]
    say = lambda k, side, aside, held, miss, s: print(k + 1, side, f"{aside:+.0f} held {held:.2f}", "wrong " + str(miss) if miss else "right")
    for mu, tilt, gap, rise, off, bounce, square, step in itertools.product(*lists):
        runs = [play(BOXES[b][0], off=off, seed=s, mu=mu, gap=gap, bounce=bounce, square=square, step=step, tipping={"tilt": tilt, "rise": rise},
                     tell=say if a.what == "one" else None) for b, s in tries]
        tips, good = sum(map(len, runs)), sum(not m for r in runs for m in r)
        wrong = {}
        for r in runs:
            for m in r:
                for name in m:
                    wrong["coin" if name == "coin" else "bar"] = wrong.get("coin" if name == "coin" else "bar", 0) + 1
        print(f"mu {mu} tilt {tilt:g} gap {gap} rise {rise} off {off:g} bounce {bounce} square {square:g}: tips {good}/{tips}, solutions {sum(not any(r) for r in runs)}/{len(runs)}", wrong or "", flush=True)


if __name__ == "__main__":
    main()

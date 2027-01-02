"""Second opinion on the stored Drawers kits, from a solver that shares nothing with the generator.

    py -3 -B lab/flush-drawers/check_drawers.py [kits.json] [plays per habit, 4000]

Two side bars with three windows each lie over three drawers. Drawer j carries one peg that stands in
window j of both side bars. One push moves one bar or drawer to any stop, if the pegs fit at every stop
on the way. The ruby lies in one drawer and comes free at its last stop.

Checked for every kit:
- the fewest pushes and the number of positions of every stored lock, solved backwards from the open drawer
- every way of laying the two side bars starts shut and can be opened, and mirror images play the same
- the top lifts only with both side bars shut: laying the bars anew then never saves a push
- how often careless pulling opens the ruby drawer within 60 pulls, followed exactly and played with dice
- from one level to the next one bar is laid anew and the lock does not get shorter
- every wall of a window hangs on the rim
Each run first refuses a broken kit: laying its bars anew on the way saves two pushes, and one number is false.

Pushing two parts at once gives no new positions: a peg between two stops of one part holds the other part
at a stop, unless it stands in an open square of four cells, and there the two pushes can follow each other.
"""
import json, math, os, random, sys

STOPS, PULLS = range(4), 60
# A bar as printed, turned over front to back, turned over end for end, half a turn flat: signs of x and y.
TURN = [(1, 1), (1, -1), (-1, 1), (-1, -1)]
PAIRS = [(a, b) for a in range(4) for b in range(4)]
BROKEN = {"nx": 2, "ny": 3, "m": 4, "seed": 0, "gem": 1,
          "bars": [{"rules": [[int(c) for c in f"{int(w, 16):016b}"] for w in bar.split()]} for bar in
                   ("baef faa9 fe76", "f1fe dd57 f176")],
          "levels": [{"pose": [1, b], "start": [0, 3 * (b > 1), 0, 0, 0], "gem": 1, "depth": d, "states": n, "luck": luck}
                     for b, d, n, luck in ((1, 10, 98, .7864), (3, 10, 91, .7864), (0, 14, 159, .1861), (2, 14, 160, .1147))]}
FAULTS = ["laying the bars anew", "lock 1,3 needs 10 pushes in 90 positions"]


class Lock:
    """One kit with its side bars laid in the given poses."""

    def __init__(self, kit, pose):
        self.ruby = 2 + kit["gem"]
        # The open cells of each bar as points: window, then the peg seen from the middle of that window.
        # A bar pulled right moves its windows right of the peg, and a drawer opens towards the player.
        self.open = [{(sx * (j - 1), sx * (3 - 2 * u), sy * (3 - 2 * v))
                      for j, window in enumerate(bar["rules"]) for u in STOPS for v in STOPS if window[4 * u + v]}
                     for bar, (sx, sy) in zip(kit["bars"], (TURN[p] for p in pose))]
        # A bar that was turned end for end comes in from the left, so it is shut at its last stop.
        self.shut = tuple(3 if TURN[p][0] < 0 else 0 for p in pose) + (0, 0, 0)
        self.known = {}

    def fits(self, at):
        return all((j - 1, 3 - 2 * at[i], 3 - 2 * at[2 + j]) in self.open[i] for i in (0, 1) for j in range(3))

    def pushes(self, at):
        """Every single push from here: slider, position after it, and whether it went until it caught."""
        if at not in self.known:
            out = self.known[at] = []
            for s in range(5):
                for step in (1, -1):
                    run, stop = [], at[s] + step
                    while stop in STOPS and self.fits(at[:s] + (stop,) + at[s + 1:]):
                        run.append(at[:s] + (stop,) + at[s + 1:])
                        stop += step
                    out += [(s, to, to is run[-1]) for to in run]
        return self.known[at]

    def spread(self, sources):
        """Fewest pushes from the nearest source to everything that can be reached."""
        far, front = dict.fromkeys(sources, 0), list(sources)
        for at in front:
            for _, to, _ in self.pushes(at):
                if to not in far:
                    far[to] = far[at] + 1
                    front.append(to)
        return far

    def solve(self):
        """Positions within reach, and a shortest way to open the ruby drawer, or None."""
        if not self.fits(self.shut):
            return {}, None
        reach = self.spread([self.shut])
        left = self.spread([at for at in reach if at[self.ruby] == 3])
        if self.shut not in left:
            return reach, None
        path = [self.shut]
        while left[path[-1]]:
            path.append(next(to for _, to, _ in self.pushes(path[-1]) if left[to] == left[path[-1]] - 1))
        return reach, path

    def choices(self, at, last, catch, greedy):
        """What a careless player may do next. The part moved last rests, unless nothing else can move."""
        can = [p for p in self.pushes(at) if p[0] != last] or self.pushes(at)
        out = [p for p in can if p[0] == self.ruby and p[1][self.ruby] > at[self.ruby]]
        if greedy and out:
            return [max(out, key=lambda p: p[1][self.ruby])]
        return [p for p in can if p[2]] if catch else can

    def careless(self, catch, greedy, plays, dice):
        """Chance to open the ruby drawer within 60 pulls: followed exactly, and the share of played games."""
        table, todo = {}, [(self.shut, None)]
        for key in todo:
            if key not in table:
                table[key] = [(to, s) for s, to, _ in self.choices(*key, catch, greedy)]
                todo += [k for k in table[key] if k[0][self.ruby] < 3]
        chance, open_now = {todo[0]: 1.0}, 0.0
        for _ in range(PULLS):
            after = {}
            for key, p in chance.items():
                for to in table[key]:
                    if to[0][self.ruby] == 3:
                        open_now += p / len(table[key])
                    else:
                        after[to] = after.get(to, 0.0) + p / len(table[key])
            chance = after
        wins = 0
        for _ in range(plays):
            key = todo[0]
            for _ in range(PULLS):
                can = table[key]
                key = can[int(dice.random() * len(can))]
                if key[0][self.ruby] == 3:
                    wins += 1
                    break
        return open_now, wins / plays


def relaid(locks):
    """Fewest pushes when the bars may be laid anew for nothing whenever both are shut and all pegs fit."""
    front = [(q, k.shut) for q, k in locks.items() if k.fits(k.shut)]
    seen, pushes = set(front), 0
    while front:
        for q, at in front:                                   # the list grows while bars are laid anew
            if at[:2] == locks[q].shut[:2]:
                for r, other in locks.items():
                    new = r, other.shut[:2] + at[2:]
                    if new not in seen and other.fits(new[1]):
                        seen.add(new)
                        front.append(new)
        if any(at[locks[q].ruby] == 3 for q, at in front):
            return pushes
        step = {(q, to) for q, at in front for _, to, _ in locks[q].pushes(at)} - seen
        seen |= step
        front, pushes = sorted(step), pushes + 1
    return None


def loose_walls(window):
    """Shut cells that no chain of shut neighbours joins to the rim. They would fall out of the print."""
    wall = {(u, v) for u in STOPS for v in STOPS if not window[4 * u + v]}
    held = [c for c in wall if {0, 3} & set(c)]
    for u, v in held:
        held += [c for c in ((u + 1, v), (u - 1, v), (u, v + 1), (u, v - 1)) if c in wall and c not in held]
    return wall - set(held)


def check(kit, plays=4000, dice=None):
    """All disagreements with one stored kit, as sentences, and a line about what was found."""
    bad, dice = [], dice or random.Random(kit["seed"])
    if (kit["nx"], kit["ny"], kit["m"]) != (2, 3, 4) or [len(b["rules"]) for b in kit["bars"]] != [3, 3]:
        return ["not two side bars with three windows of 4 by 4 stops each"], ""
    for i, bar in enumerate(kit["bars"]):
        for j, window in enumerate(bar["rules"]):
            if len(window) != 16 or set(window) - {0, 1}:
                return [f"window {j} of side bar {i} is not 16 cells of 0 and 1"], ""
            if loose_walls(window):
                bad.append(f"window {j} of side bar {i} has a wall without a hold at {sorted(loose_walls(window))}")
    locks = {q: Lock(kit, q) for q in PAIRS}
    solved = {q: k.solve() for q, k in locks.items()}
    depth = {q: path and len(path) - 1 for q, (_, path) in solved.items()}
    for a, b in PAIRS[:8]:                                       # the other eight are their mirror images
        lock, twin = [(depth[q], len(solved[q][0])) for q in ((a, b), (a ^ 2, b ^ 2))]
        if lock[0] is None:
            bad.append(f"bars laid {a},{b} " + ("never open" if locks[a, b].fits(locks[a, b].shut) else "cannot start shut"))
        if lock != twin:
            bad.append(f"bars laid {a},{b} need {lock[0]} pushes in {lock[1]} positions, their mirror image {twin}")
    easiest = min((d for d in depth.values() if d), default=None)
    if relaid(locks) != easiest:
        bad.append(f"laying the bars anew on the way opens the ruby drawer in {relaid(locks)} pushes instead of {easiest}")
    pulled = [max(abs(at[i] - k.shut[i]) for q, k in locks.items() for at in solved[q][0]) for i in (0, 1)]
    if kit.get("pulled", pulled) != pulled:
        bad.append(f"side bars come out to stops {pulled}, stored {kit['pulled']}")
    if len(kit["levels"]) != 4:
        bad.append(f"{len(kit['levels'])} levels instead of 4")
    names = [min(tuple(l["pose"]), (l["pose"][0] ^ 2, l["pose"][1] ^ 2)) for l in kit["levels"] + kit.get("extras", [])]
    if len(set(names)) < len(names):
        bad.append("two stored locks are the same or mirror images")
    for n, (one, two) in enumerate(zip(kit["levels"], kit["levels"][1:]), 1):
        if sum(a != b for a, b in zip(one["pose"], two["pose"])) != 1 or one["depth"] > two["depth"]:
            bad.append(f"from level {n} to {n + 1} more than one bar is laid anew, or the lock gets shorter")
    for n, level in enumerate(kit["levels"] + kit.get("extras", [])):
        q = tuple(level["pose"])
        lock, (reach, path), name = locks[q], solved[q], f"lock {q[0]},{q[1]}"
        if tuple(level["start"]) != lock.shut or level["gem"] != kit["gem"]:
            bad.append(f"{name} does not start with everything shut and the ruby in drawer {kit['gem']}")
        if (level["depth"], level["states"]) != (depth[q], len(reach)):
            bad.append(f"{name} needs {depth[q]} pushes in {len(reach)} positions, stored {level['depth']} in {level['states']}")
        odds = [lock.careless(c, g, plays, dice) for g in (False, True) for c in (False, True)]
        for h, (exact, share) in enumerate(odds):
            if abs(share - exact) > 4.5 * math.sqrt(max(exact * (1 - exact), 1 / plays) / plays):
                bad.append(f"{name} habit {h + 1}: {share:.4f} of the games opened it, the chain says {exact:.4f}")
        best = max(exact for exact, _ in odds)
        if abs(best - level["luck"]) > 0.00006:
            bad.append(f"{name} opens by careless pulling with chance {best:.4f}, stored {level['luck']}")
    return bad, f"levels {[l['depth'] for l in kit['levels']]}, all eight locks {sorted(depth[q] or 0 for q in PAIRS[:8])}"


def main(args):
    path = args[0] if args else os.path.join(os.path.dirname(os.path.abspath(__file__)), "kits-drawers.json")
    kits = json.load(open(path, encoding="utf-8"))
    faults, wrong = check(BROKEN)[0], 0
    if [a[:len(b)] for a, b in zip(faults, FAULTS)] != FAULTS or len(faults) != len(FAULTS):
        print("the broken kit must be refused for its two faults, found:", *faults, sep="\n  ")
        return 1
    for kit in kits:
        bad, line = check(kit, int(args[1]) if len(args) > 1 else 4000)
        wrong += bool(bad)
        print(f"kit {kit['seed']}: {line}" + "".join(f"\n  DISAGREES: {b}" for b in bad))
    print(f"{len(kits)} kits, {wrong} with disagreements. The broken kit was refused")
    return 1 if wrong or not kits else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

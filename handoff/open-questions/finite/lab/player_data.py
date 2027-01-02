"""Test the numbers of difficulty.py on public solving data from three studies.

    python -B lab/player_data.py rush     PATH/rush_hour           [--bonus 0,5,25,100]
    python -B lab/player_data.py tower    PATH/rush_hour
    python -B lab/player_data.py sokoban  PATH/fun-puzzles_cogsci25
    python -B lab/player_data.py corpus   PATH/fun-puzzles_cogsci25

PATH holds clones of https://github.com/WeiJiMaLab/rush_hour (Olieslagers and Ma) and
https://github.com/cogtoolslab/fun-puzzles_cogsci25 (Chu, Zheng and Fan). Both are under
the MIT licence. Only sums over players are printed.

Human numbers for one puzzle
    solved   share of all attempts that reach the goal
    time     median seconds, where an unfinished attempt counts as longer than every other
    effort   mean over players of the centered rank of this puzzle among the player's own
             puzzles by time, with unfinished ones last. It removes fast and slow players.
"""
import argparse
import ast
import csv
import glob
import json
import os
import statistics
from collections import defaultdict

import numpy as np
from scipy.stats import rankdata

from difficulty import explore, luck, switches, walk

FAR = float("inf")
csv.field_size_limit(10 ** 9)


def human(attempts):
    """attempts: {player: {puzzle: seconds or FAR}}"""
    times, ranks = defaultdict(list), defaultdict(list)
    for own in attempts.values():
        for puzzle, t in own.items():
            times[puzzle].append(t)
        if len(own) > 1:
            names = list(own)
            order = rankdata([min(own[p], 1e15) for p in names])
            for p, r in zip(names, order):
                ranks[p].append((r - .5) / len(names) - .5)
    return {p: {"players": len(t), "solved": sum(x < FAR for x in t) / len(t),
                "time": statistics.median_low(t), "effort": statistics.fmean(ranks[p])}
            for p, t in times.items()}


def reliability(attempts, table, draws=200, seed=2):
    """Agreement of two random halves of the players, stepped up to all players.

    Returned for effort itself and for the part of effort that length does not explain.
    The second number is the share of repeatable differences between puzzles of equal length.
    """
    names, players = sorted(table), sorted(attempts)
    length, rng, out = rankdata([table[n]["length"] for n in names]), np.random.default_rng(seed), []
    for _ in range(draws):
        mix = rng.permutation(len(players))
        halves = [human({players[i]: attempts[players[i]] for i in part}) for part in np.array_split(mix, 2)]
        if any(n not in h for n in names for h in halves):
            continue
        a, b = (rankdata([h[n]["effort"] for n in names]) for h in halves)
        out.append([np.corrcoef(a, b)[0, 1], np.corrcoef(rest(a, length), rest(b, length))[0, 1]])
    r = np.mean(out, axis=0)
    return 2 * r / (1 + r)


def rest(ranks, base):
    """What a straight line in `base` leaves of `ranks`."""
    return ranks - np.polyval(np.polyfit(base, ranks, 1), base)


def machine(start, moves, goal, bonuses, cap=2_000_000):
    g = explore(start, moves, goal, cap)
    routes, movers, changes, groups = switches(g)
    row = {"states": g.count, "length": g.length, "routes": routes, "movers": len(movers),
           "changes": changes, "switches": groups, "luck": luck(g)}
    for b in bonuses:
        row["walk%d" % b], error = walk(g, b)
        assert error < 1e-6, error
    row["walk"] = row["walk%d" % bonuses[0]]
    return row


# ---- Rush Hour ------------------------------------------------------------------------

def rush_puzzle(path):
    """Cars on 6 by 6. One move slides one car any distance. Won when red can drive out."""
    cars = json.load(open(path))["cars"]
    cars.sort(key=lambda c: not c["player"])
    lanes, start = [], []
    for c in cars:
        row, col = divmod(c["position"], 6)
        flat = c["orientation"] == "horizontal"
        lane, t = (row, col) if flat else (col, row)
        masks = [sum(1 << (6 * lane + k if flat else 6 * k + lane) for k in range(a, a + c["length"]))
                 for a in range(7 - c["length"])]
        lanes.append(masks)
        start.append(t)
    row = cars[0]["position"] // 6

    def full(s):
        return sum(m[t] for m, t in zip(lanes, s))

    def goal(s):
        ahead = sum(1 << (6 * row + k) for k in range(s[0] + cars[0]["length"], 6))
        return not full(s) & ahead

    def moves(s):
        board = full(s)
        for i, masks in enumerate(lanes):
            rest = board & ~masks[s[i]]
            for d in (1, -1):
                t = s[i] + d
                while 0 <= t < len(masks) and not masks[t] & rest:
                    yield i, s[:i] + (t,) + s[i + 1:]
                    t += d
    return tuple(start), moves, goal


def rush(path, bonuses):
    rows = defaultdict(list)
    for r in csv.DictReader(open(path + "/data/raw_data/all_subjects.csv")):
        rows[r["subject"]].append(r)
    attempts = {}
    for player, log in rows.items():                # the same exclusions as the study
        t = [int(r["t"]) for r in log]
        t = [x for x in t if x >= t[0]]
        long = t[-1] - t[0] >= 3600_000 or len({r["instance"] for r in log}) == 70
        if not long or not any(r["event"] == "win" for r in log) or min(np.diff(t)) < 0:
            continue
        own = {}
        for r in log:
            own.setdefault(r["instance"], []).append(r)
        attempts[player] = {}
        for name, part in own.items():
            if not name.startswith("prb"):
                continue
            win = next((int(r["t"]) for r in part if r["event"] == "win"), None)
            first = int(part[0]["t"])
            if win is None and part[-1]["event"] != "surrender" and name == log[-1]["instance"]:
                continue                            # the session ended, the player did not give up
            attempts[player][name] = (win - first) / 1000 if win else FAR
    table, folder = human(attempts), path + "/data/raw_data/problems/"
    for name in [n for n in table if not os.path.exists(folder + n + ".json")]:
        print("no board in the public files for", name, "with", table.pop(name)["players"], "players")
    for name, row in table.items():
        row.update(machine(*rush_puzzle(folder + name + ".json"), bonuses))
        row["filed"] = int(name.split("_")[1]) - 2  # shortest length according to the study
    return table, attempts


# ---- Tower of London ------------------------------------------------------------------

def tower_moves(s):
    for i, peg in enumerate(s):
        if peg:
            for j, size in enumerate((3, 2, 1)):
                if j != i and len(s[j]) < size:
                    after = list(s)
                    after[i], after[j] = peg[:-1], s[j] + peg[-1:]
                    yield peg[-1], tuple(after)


def tower(path, bonuses):
    read = lambda text: tuple(tuple(b for b in peg if b) for peg in ast.literal_eval(text))
    attempts, puzzles = {}, {}
    for player, file in enumerate(sorted(glob.glob(path + "/data/tower_of_london/subject_data/*.csv"))):
        own = defaultdict(list)
        for r in csv.DictReader(open(file)):
            if r["tol_problem_id"] not in ("", "practice") and r["task"] in ("tol_tohand", "tol_toboard", "tol_feedback"):
                own[r["tol_problem_id"]].append(r)
        attempts[player] = {}
        for name, log in own.items():
            goal = read(log[0]["tol_target"])
            first = log[0]
            held = ({1, 2, 3} - {b for peg in read(first["current_position"]) for b in peg}).pop()
            peg = int(first["mouse_click"][-1]) - 1
            start = tuple(p + (held,) if i == peg else p for i, p in enumerate(read(first["current_position"])))
            assert puzzles.setdefault(name, (start, goal)) == (start, goal)
            done = [k for k, r in enumerate(log) if read(r["current_position"]) == goal]
            clicks = log[:done[0] + 1] if done else log
            attempts[player][name] = sum(float(r["rt"] or 0) for r in clicks) / 1000 if done else FAR
    table = human(attempts)
    for name, row in table.items():
        start, goal = puzzles[name]
        row.update(machine(start, tower_moves, lambda s: s == goal, bonuses))
    return table, attempts


# ---- Sokoban --------------------------------------------------------------------------

def sokoban_puzzle(rows):
    """A move is one push. Walking is free, so a state is the boxes and the walker's region."""
    wide = max(map(len, rows))
    text = "".join(r.ljust(wide) for r in rows)
    wall = {i for i, c in enumerate(text) if c == "#"}
    goals = frozenset(i for i, c in enumerate(text) if c in ".*+")
    boxes = tuple(i for i, c in enumerate(text) if c in "$*")
    walker = next(i for i, c in enumerate(text) if c in "@+")
    size = len(text)

    def region(boxes, at):
        seen, todo = {at}, [at]
        for c in todo:
            for d in (1, -1, wide, -wide):
                n = c + d
                if 0 <= n < size and n not in wall and n not in boxes and n not in seen:
                    seen.add(n)
                    todo.append(n)
        return seen

    def moves(s):                                   # boxes keep their names
        place, at = s
        full = set(place)
        walk = region(full, at)
        for i, b in enumerate(place):
            for d in (1, -1, wide, -wide):
                n = b + d
                if b - d in walk and 0 <= n < size and n not in wall and n not in full:
                    after = place[:i] + (n,) + place[i + 1:]
                    yield i, (after, min(region(set(after), b)))
    return (boxes, min(region(set(boxes), walker))), moves, lambda s: goals <= set(s[0])


def sokoban(path, bonuses):
    attempts, layouts = defaultdict(dict), {}
    out = {r["gameID"] for r in csv.DictReader(open(path + "/data/study2/production2_exclusions.csv"))}
    for r in csv.DictReader(open(path + "/data/study2/production2_testTrials.csv")):
        if r["gameID"] in out:
            continue
        name = r["collection_name"] + " " + r["level_name"]
        layouts[name] = ast.literal_eval(r["layout"])
        attempts[r["gameID"]][name] = float(r["solveDuration"]) if r["solved"] == "1" else FAR
    table = human(attempts)
    for name, row in table.items():
        row.update(machine(*sokoban_puzzle(layouts[name]), bonuses))
    return table, attempts


def corpus(path, bonuses, cap=60_000):
    """Web levels. Here `solved` is solvers over players and there are no times."""
    table = {}
    for r in csv.DictReader(open(path + "/results/csv/study1/full_sokobanonline_df_FINAL.csv")):
        if int(r["num_boxes"]) > 5 or int(r["num_valid_tiles"]) > 30:
            continue
        name = r["Collection_Name"] + " " + r["Level_Name"]
        try:
            row = machine(*sokoban_puzzle(ast.literal_eval(r["layout"])), bonuses, cap)
        except (ValueError, StopIteration, TypeError) as error:
            print("left out:", name, error)
            continue
        solved = float(r["completion_rate"])
        table[name] = {"players": int(r["num_played"]), "solved": solved, "time": None,
                       "effort": -solved, "steps": int(float(r["optimal_solution_length"] or 0)), **row}
    return table, None


# ---- Tables ---------------------------------------------------------------------------

def compare(table, keys, goal="effort", draws=2000, seed=1):
    """Rank correlation of every number with the human one, with 95 % bootstrap intervals.

    `extra` is the partial rank correlation once the shortest length is known.
    """
    names, rng = sorted(table), np.random.default_rng(seed)
    y = np.array([table[n][goal] for n in names], float)
    length = rankdata([table[n]["length"] for n in names])
    print("\n%-10s %6s  %-15s %6s  %-15s over %d puzzles, against %s" % (
        "number", "rho", "interval", "extra", "interval", len(names), goal))
    for k in keys:
        if any(table[n].get(k) is None for n in names):
            continue
        x = np.array([table[n][k] for n in names], float)
        if len(set(x)) < 2:
            continue

        def score(pick):
            a, b = rankdata(x[pick]), rankdata(y[pick])
            base = rankdata(length[pick])
            part = np.corrcoef(rest(a, base), rest(b, base))[0, 1] if k not in ("length", "filed") else np.nan
            return np.corrcoef(a, b)[0, 1], part
        with np.errstate(all="ignore"):
            boot = np.array([score(p) for p in rng.integers(0, len(names), (draws, len(names)))])
            (r, part), low, high = score(np.arange(len(names))), *np.nanquantile(np.nan_to_num(boot), (.025, .975), axis=0)
        line = "%-10s %6.2f  %5.2f to %4.2f  " % (k, r, low[0], high[0])
        print(line if np.isnan(part) else line + "%6.2f  %5.2f to %4.2f" % (part, low[1], high[1]))


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("study", choices=["rush", "tower", "sokoban", "corpus"])
    parser.add_argument("path")
    parser.add_argument("--bonus", default="25")
    parser.add_argument("--save", help="write the table of puzzles as JSON")
    args = parser.parse_args()
    bonuses = [int(b) for b in args.bonus.split(",")]
    table, attempts = globals()[args.study](args.path, bonuses)
    keys = ["states", "length", "filed", "steps", "routes", "movers", "changes", "switches", "luck"] + ["walk%d" % b for b in bonuses]
    shown = [k for k in keys if k not in ("filed", "steps") and not k.startswith("walk")] + ["walk"]
    print("%-28s %7s %6s %8s %7s" % ("puzzle", "players", "solved", "time", "effort") + "".join("%9s" % k for k in shown))
    for name, r in sorted(table.items(), key=lambda kv: kv[1]["effort"]):
        cells = ["-" if r.get(k) is None else "%.1f" % r[k] if k in ("walk", "luck") else "%.3g" % r[k] if r[k] >= 1e6 else str(r[k])
                 for k in shown]
        print("%-28s %7d %6.2f %8s %7.2f" % (
            name[:28], r["players"], r["solved"], "-" if r["time"] in (None, FAR) else "%.1f" % r["time"], r["effort"])
            + "".join("%9s" % c for c in cells))
    compare(table, keys)
    if attempts:
        print("\nhalves of the players agree at %.2f, and at %.2f once length is known" % tuple(reliability(attempts, table)))
    if args.save:
        json.dump(table, open(args.save, "w"), indent=1, sort_keys=True)


if __name__ == "__main__":
    main()

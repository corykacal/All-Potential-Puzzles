"""Lay out the kinds of puzzle in research/puzzles/untried_kinds.md.

python -B lab/puzzle_holes.py            counts: ruled out, too easy, kinds left in logic
python -B lab/puzzle_holes.py --pairs    pairs of values that no listed puzzle has together
python -B lab/puzzle_holes.py --check    every result named here is in the index

A kind is one value for each of eight choices. RULED_OUT and EASY name the result that closes a
combination. kind_in_logic() gives the puzzle that a combination is equal to as a set of positions
and moves. EXAMPLES is a short list of known puzzles, sorted into kinds by hand.
"""
import argparse
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

AXES = {
    "stop": ("pair", "third", "weight", "catch", "friction", "magnet", "cord"),
    "back": ("yes", "no"),
    "places": ("two", "more"),
    "seen": ("all", "outside", "no start"),
    "goal": ("out", "whole", "works", "across"),
    "rules": ("fixed", "between", "during", "moved"),
    "task": ("reach", "few", "round", "next"),
    "carry": ("no", "yes"),
}
NAMES = tuple(AXES)

# Each line: short name, the results it rests on, the test. First match counts.
RULED_OUT = (
    ("one-way without a part that prefers one direction", ("one_way_needed", "push_back"),
     lambda k: k["back"] == "no" and k["stop"] in ("pair", "third", "cord")),
    ("a count of moves that can be taken back", ("machine_iff_undoable",),
     lambda k: k["task"] == "few" and k["back"] == "yes"),
    ("a way round with two places and pairs only", ("every_loop_shrinks",),
     lambda k: k["task"] == "round" and k["places"] == "two" and k["stop"] == "pair"),
)
EASY = (
    ("two places and pairs only: every helpful move is safe", ("two_places", "corner_contacts"),
     lambda k: k["places"] == "two" and k["stop"] == "pair"),
)
# Results behind kind_in_logic().
EQUAL = ("machine_iff_undoable", "one_latch", "universal_box", "free_labels", "blind_play",
         "finite_motion_map")

# stop, back, places, seen, goal, rules, task, carry
EXAMPLES = {
    "Rush Hour": "pair yes more all out fixed reach no",
    "Burrs": "pair yes more outside out fixed reach no",
    "Cast P&P": "pair yes more all out fixed next no",
    "Soma cube": "pair yes more all whole fixed reach no",
    "Panex": "pair yes more all across fixed reach no",
    "Chinese rings": "third yes two all out fixed reach no",
    "Rubik's Cube": "third yes more all whole fixed reach yes",
    "Rubik's Magic": "pair yes more all whole fixed reach yes",
    "String disentanglement": "cord yes more all out fixed round no",
    "6 Key Box": "pair yes more all out fixed reach no",
    "Saunders' Puzzle": "pair yes more all out between reach no",
    "Revomaze Bronze": "pair yes more outside out moved reach no",
    "Turnstile": "pair yes more all across moved reach no",
    "Amaze": "pair yes more all across during reach no",
    "Crankity": "pair yes more all works between reach no",
    "Trick locks": "catch no more outside out fixed reach no",
    "Toy maze with flaps": "catch no more outside across fixed reach no",
    "Tilt": "weight no more all out fixed reach no",
    "Side Step": "weight no more all across fixed reach no",
    "Temple Twist": "weight no more all across during reach no",
    "Magnet Unlock": "magnet yes more outside out fixed reach no",
    "Hysteresis Key": "friction no more all out moved reach yes",
}


def split(text):
    """'seen' has a value of two words, so 'no start' is written no_start in a list."""
    return dict(zip(NAMES, (w.replace("_", " ") for w in text.split())))


def kinds():
    for values in product(*AXES.values()):
        yield dict(zip(NAMES, values))


def closed(kind, rules=RULED_OUT):
    return next((name for name, _, test in rules if test(kind)), None)


def kind_in_logic(kind):
    """What is left when only positions and moves count: can moves be taken back, is the start known.

    What stops a move, the number of places, hidden inner parts, the goal, the card in use and carried
    parts are all part of the position or of a label on it. Counting moves and remembering the way
    round put a counter or a list of turns into the position. The counter is one-way, which 'back'
    already says.
    """
    return kind["back"], "unknown" if kind["seen"] == "no start" else "known"


def missing_pairs():
    """Pairs of values that are possible together but that no listed puzzle has together."""
    open_kinds = [k for k in kinds() if not closed(k)]
    examples = [split(t) for t in EXAMPLES.values()]
    for a, b in combinations(NAMES, 2):
        possible = {(k[a], k[b]) for k in open_kinds}
        have = {(k[a], k[b]) for k in examples}
        for x, y in product(AXES[a], AXES[b]):
            if (x, y) in possible:
                yield a, x, b, y, (x, y) in have


def known_ids():
    sys.path.insert(0, str(ROOT / "lab"))
    import index
    ids = {e["id"] for source in (index.books, index.lean_rows, index.family_rows) for e in source()}
    lean = (ROOT / "index/lean.csv").read_text(encoding="utf-8")
    return ids | set(lean.replace(",", " ").split())


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    parser.add_argument("--pairs", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        named = {i for rules in (RULED_OUT, EASY) for _, ids, _ in rules for i in ids} | set(EQUAL)
        lost = sorted(named - known_ids())
        print("not in the index: " + ", ".join(lost) if lost else f"all {len(named)} results are in the index")
        return bool(lost)
    if args.pairs:
        rows = list(missing_pairs())
        for a, x, b, y, have in rows:
            if not have:
                print(f"{a} {x} + {b} {y}")
        print(f"{sum(not r[4] for r in rows)} of {len(rows)} possible pairs have no listed example")
        return 0
    everything = list(kinds())
    print(len(everything), "combinations")
    for name, count in Counter(filter(None, map(closed, everything))).items():
        print(f"{count:6} ruled out: {name}")
    left = [k for k in everything if not closed(k)]
    easy = [k for k in left if closed(k, EASY)]
    print(f"{len(easy):6} too easy: {EASY[0][0]}")
    print(f"{len(left) - len(easy):6} left")
    print(len({kind_in_logic(k) for k in left}), "kinds in logic:", sorted({kind_in_logic(k) for k in left}))
    print(len({t for t in EXAMPLES.values()}), "combinations have a listed example")
    return 0


if __name__ == "__main__":
    sys.exit(main())

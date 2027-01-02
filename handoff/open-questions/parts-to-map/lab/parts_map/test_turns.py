"""Two turning puzzles with answers known on paper. python3 -B lab/parts_map/test_turns.py

1. A bar 40 x 6 x 4 between two plates 4.6 apart. It can pitch by the angle a with 4 cos a + 40 sin a = 4.6.
2. A double pyramid with tips 10 from its middle turns round in a box 15 x 8 x H (half sizes). Half way both
   crossways tips need 10|u_y| <= 8 and 10|u_z| <= H with u_y^2 + u_z^2 = 1, so it needs H >= 6.
Every answer is checked again with whole numbers by the checker in turns.py."""
import json, math, pathlib
from turns import solve, short

HERE = pathlib.Path(__file__).resolve().parent / "examples"


def bar(height, pitch):
    plates = [[-60000, -60000, -5000, 60000, 60000, 0], [-60000, -60000, height, 60000, 60000, height + 5000]]
    return dict(name="turn_bar_slot", unit="um",
        parts=[dict(name="Slot", fixed=True, boxes=plates), dict(name="Bar", boxes=[[-20000, -3000, 100, 20000, 3000, 4100]])],
        turn=dict(stop={"Bar": ["x", "y", "rz"]}, tilt={"Bar": [.3, .3, .001]}, room={"Bar": [[-1000, -1000, -3000], [1000, 1000, 3000]]}),
        goal=dict(tilt={"Bar": [[None, pitch, None], [None, None, None]]}))


def spindle(h, a=10000, b=2000, half=(15000, 8000), wall=5000, tol=.2):
    size = (*half, h); boxes = []
    for axis in range(3):
        for side in (0, 1):
            lo, hi = [-x - wall for x in size], [x + wall for x in size]
            if side: lo[axis] = size[axis]
            else: hi[axis] = -size[axis]
            boxes.append(lo + hi)
    tips = [[a, 0, 0], [-a, 0, 0], [0, b, 0], [0, -b, 0], [0, 0, b], [0, 0, -b]]
    return dict(name="turn_spindle", unit="um", parts=[dict(name="Chamber", fixed=True, boxes=boxes), dict(name="Spindle", pieces=[tips])],
        turn=dict(full=["Spindle"], room={"Spindle": [[-x for x in size], list(size)]}),
        goal=dict(chart={"Spindle": 3}, tilt={"Spindle": [[-tol] * 3, [tol] * 3]}))


if __name__ == "__main__":
    lo, hi = 0., .3
    for _ in range(60):
        m = (lo + hi) / 2
        if 4 * math.cos(m) + 40 * math.sin(m) < 4.6: lo = m
        else: hi = m
    most = math.tan(lo / 2)
    for factor, want in ((.9, "solved"), (.98, "solved"), (1.02, "blocked"), (1.1, "blocked")):
        r = solve(bar(4600, most * factor)); print("bar", factor, r["status"], r["checked"]); assert r["status"] == want
    for h in (6.1, 6.5, 8):
        r = solve(spindle(int(h * 1000))); print("spindle", h, r["status"], r["checked"]); assert r["status"] == "solved"
    HERE.mkdir(exist_ok=True)
    for p in (bar(4600, round(most * .9, 6)), spindle(6500)):
        (HERE / (p["name"] + ".json")).write_text(json.dumps(p) + "\n")
    print("all as expected")

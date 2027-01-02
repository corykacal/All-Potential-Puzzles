"""Fixed cases for tip_sim.py, in under a minute: py -3 -B lab/landslide/test_tip_sim.py

Without MuJoCo only the copy of the rules is checked and the rest is skipped, which the last line says."""
import importlib.util, math, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
have = importlib.util.find_spec("mujoco")
if not have:
    print("MuJoCo is not installed: pip install mujoco. Nothing was checked.")
    sys.exit(0)
import numpy as np
import tip_sim as t

# The rules written down here agree with the fewest tips that the generator found.
for picture, fewest in t.BOXES:
    assert len(t.Rules(picture).solve()) == fewest, picture

# One bar on a slope that comes and goes slowly: it stays below the friction angle, runs above it, and takes the time of the textbook.
LONE = "AA..../....../....../....../....../o.....>"
def bar(mu, tilt, rise=1.5, **how):
    s = t.Sim(LONE, mu=mu, scatter=0)
    log = []
    s.tip("R", tilt=tilt, rise=rise, back=rise, watch=lambda s: log.append(s.places()[1][0]), **how)
    return np.array(log) * t.P
for mu in (.2, .4, .6):
    angle = math.degrees(math.atan(mu))
    low, high = bar(mu, angle - 2), bar(mu, angle + 3, most=4)
    assert low[-1] - low[0] < .5, (mu, low[-1])
    assert abs(high[-1] - 4 * t.P) < 1, (mu, high[-1])
log = bar(.4, 60, .15)
a = t.G * (math.sin(math.radians(60)) - .4 * math.cos(math.radians(60)))
i, j = np.searchsorted(log, [40, 120])                       # two places on the way, both after the tilt is complete
v = (log[i + 5] - log[i - 5]) / .010
took, want = (j - i) * .001, (math.sqrt(v * v + 2 * a * 80) - v) / a
assert abs(took - want) < .1 * want, (took, want)

# A whole solution in a box with the usual friction.
good = t.play(t.BOXES[1][0], mu=.4, tipping={"tilt": 50, "rise": .4})
assert len(good) == 6 and not any(good), good

# These must fail: friction 1.0 at 20 degrees moves nothing, and 30 degrees are too few for friction 0.6.
for mu, tilt in ((1.0, 20), (.6, 30)):
    bad = t.play(t.BOXES[0][0], mu=mu, tipping={"tilt": tilt, "rise": .4})
    assert all(bad), (mu, tilt, bad)
print("tip_sim: rules, friction angle, speed, one good solution and two that must fail are as expected")

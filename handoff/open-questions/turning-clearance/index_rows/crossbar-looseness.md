# Index changes for crossbar_tilt.md

**open_questions.md**, row "How loose may crossed bars be?", new text:

| [How loose may crossed bars be?](universal/crossbar_tilt.md) | Tilt in space is bounded by a written proof with its inequalities in Lean. In Flush turning a bar does not help a cheat, so with a lid that stays straight and no round home place the limit is exactly the one for side play, 2.382 mm. With the play of the lid and with tilt the limit lies between 2.25 and 2.34 mm. By arithmetic a long curled maze wall gives about 1 mm under 50 to 100 N. | (T) Read the written proofs a second time. Close the gap from 2.25 to 2.34 mm. Treat Drawers, where the first crossing lies outside its guide, and mazes with a round home place. Push one printed pin and one printed curled wall. |

**index/theorems.md**

### bar_tilt
- status: written
- where: research/universal/crossbar_tilt.md; proofs/BarTilt.lean; lab/crossbar_tilt.py
- says: A box of length L, width B and thickness t between planes t+s apart has (L-t)u+(B-t)v at most s for the sines u, v of nod and roll. Exact bounds for the drift of every pin in space follow, and the no-cheat theorem for crossed bars holds with them. If every crossing lies deeper in its guide than a pin is from the middle of its maze, up to a stated second order condition, turning bars do not lower the limit for side play.
- limits: The inequalities and the last step for motions in small steps are Lean. The step from solid bars to them is written. Exact only without a round home place and with guides that do not turn. Bending is arithmetic, nothing was printed.
- for: T
- needs: BarTilt

**index/lean.csv**

BarTilt,flat_box flat_box_again pin_along pin_across leaves_wall turning_idle open_near no_passing,Exact bounds for the tilt of a flat box between two planes and for the drift of a pin between two loose crossed bars; turning a guided bar brings a pin no closer to passing than shifting; any motion in small steps of all bars at once joins only what legal pushes join,OneBody,T

**research/families.csv**, claim `bar_tolerance`: its limit "tilt is only sampled" is out of date. Point to `bar_tilt`.

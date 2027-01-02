# One ball in a sealed block: every finite puzzle by tilting alone

Status of this file: draft. The discrete maze, with six tilt directions and a ball that fills one cell, is complete in Lean (`exact`, `never_stuck` in [OneBallTilt.lean](../../proofs/OneBallTilt.lean)). The round valve for slow tilts in every direction has a plan and no written proof. The program [one_ball_tilt.py](../../lab/one_ball_tilt.py) finds no way back through a flat version of the valve over all critical directions. Its test of the round valve in space did not finish in 100 seconds, so there is no result for it.

## Plan of the result

A puzzle is a finite directed graph: N positions and M moves (one-way, loops and repeated moves allowed).
The object is one solid block with a hollow inside and one loose ball.

1. Each position is a round room. Each move u to v is a duct that starts at a hole in the wall of room u and ends in room v.
2. Each duct contains one valve: a round room into which the duct enters through a nozzle. The nozzle is a tube that stands out from the wall far into the room and ends in a mushroom head with an undercut rim. The way out of the valve room is a hole in the wall behind the plane of the mouth.
3. In a round room under slow tilting the ball stays pressed on the wall at the lowest point, so it never flies across the room. The only falls start at the nozzle rim or at the hole. At the rim the ball can only leave when gravity points away from the mouth plane. At the hole the ball starts behind the mouth plane, and one straight fall cannot first rise past the plane and then sink into the mouth. So the ball never comes back into the nozzle.
4. Everything except the nozzle is two-way, so inside the region of a position the player can always reach every exit.

Limits that are part of the result:

- If the hand may turn the block while the ball is still falling, every connected hollow can be crossed both ways.
- If the ball may be balanced on top of a round ridge, even an arbitrarily slow hand can carry it back along the wall into the mouth.
- Without loss of energy (no friction, elastic bounces) each play can be run backwards in time.

So the one-way move comes from gravity together with lost energy, a hand that waits for the ball, and no balancing.

Discrete core: a maze of unit cells in space, full tilts in the six axis directions. Nodes sit on the diagonal (j,0,j); each position owns a run of nodes joined by a staircase; node j that starts a move owns the column above it up to level j+1, and a wire in the plane y = j+1 leads to the column of the goal position.

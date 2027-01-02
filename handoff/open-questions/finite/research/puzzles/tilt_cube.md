# When can three balls on one cube all be brought home?

**Unfinished note. Three balls lie in three mazes on three faces of a cube that meet at a corner, and every tip of the cube moves all of them. The last tip never brings all three home together, so at least one ball has to wait on its target. If two balls can be parked on their targets, the third can walk any route that keeps to the two sides on which the others rest.**

The rules, generator and solver are in [tiltcube.js](../../classics/tiltcube/tiltcube.js). [look.png](../../classics/tiltcube/look.png) shows the start and the solved cube. Its appeal has not been judged yet. Nobody has printed or played it.

## What holds for every three mazes

A **tip** puts a new side underneath. The ball whose maze is level afterwards stays, and the other two roll. A **deep lean** is a tip and the tip back. A **light lean** moves only one ball.

| Statement | Name in Lean |
|---|---|
| Before the winning tip at least one ball is already home | `one_home_before` |
| A win needs two targets with a wall toward the same side, on the axis of the third | `win_needs_wall` |
| Any route for one ball alone can be played on the whole cube, and balls parked where they hold stay there | `lift` |
| If all targets can be at rest together and the level one has a wall toward another side, the third ball can follow every route that stands on those two sides, and the other two never leave | `park` |
| If one ball gets home alone, the second on the sides that keep the first, and the third on the sides that keep both, the cube is winnable from everywhere and no ball leaves its target again | `staged` |
| If ball a needs k(a) pulls, a win takes at least half of k(0) + k(1) + k(2) moves | `half_sum` |
| Deep leans shorten solutions and never add reachable positions | `deep_is_two_tips` |

Status: `Lean-accepted` in [TiltCube.lean](../../proofs/TiltCube.lean).

## Small cubes, listed completely

With mazes of three by three cells and tips only there are 602,112 cubes whose start is at rest. Away from the start they have 122,817,252 triples of targets that can rest together and that each ball can reach alone. Together only 66,397,356 of these can be won. The longest shortest solution has 20 tips. In 53,332,040 of the winnable triples no ball has to leave its target again. In 13,065,316 some ball must, up to four times.

So leaving a target is a feature that the generator selects. It is not forced by the rules. All sixty generated cubes of four by four cells, lengths 7 to 12 and ten seeds each, need exactly one such departure, and their stored lengths are the shortest ones.

Status: `computed` with [tilt_cube.cpp](../../lab/tilt_cube.cpp). [tilt_cube.py](../../lab/tilt_cube.py) is a slow second solver for single cubes. The count with leans allowed was run for half of all cubes only, where the longest shortest solution has 14 moves.

## What is missing

1. Have the picture judged before anything else is built.
2. Real trays, lids, a way to load the balls, and one whole solution with a rolling ball and sloped floors.
3. A test for winnable triples that is both necessary and sufficient. `staged` is sufficient only and explains few of the cases with tips alone.
4. The unfinished Lean file with small cubes checked completely.

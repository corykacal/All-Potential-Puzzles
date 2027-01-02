# One ball in a tilted tray plays every finite puzzle

Status: points 1 to 5 are accepted by Lean, points 6 to 8 are written. All of it holds for full tilts only: every tilt is held until the ball rests. Read a second time, see the last section.

**Take any puzzle with N positions, also with one-way moves. There is a flat tray of walls with one ball in it that is this puzzle.** The player tilts the tray left, right, up or down, and the ball rolls until a wall stops it. The tray is painted with stripes. The stripe where the ball rests is the position. No latch is needed and nothing is hidden. The rolling itself makes the one-way moves.

If the same ball is pushed by hand from cell to cell, every move can be taken back. Then a flat tray also fails for some puzzles that can be reversed, for example seven positions with a move between any two. So the tilt adds two things: one-way moves, and corridors that cross.

## The theorem

Cells are unit squares, open or wall. A tilt sends the ball in one of four directions until the next cell is a wall. A resting place is a cell to which the ball can roll from another open cell. The meaning of "is this puzzle" is `Mech.Is` from [Motion.lean](../../proofs/Motion.lean).

**1. One ball is enough** (Lean, `one_ball`). For every puzzle Z with N positions the tray `ballTray Z` is Z. It shows every position. From every resting place, the plays with exactly k changes of the stripe lead exactly to the positions that Z reaches with k moves. Every tilt is allowed at every time.

**2. Time** (Lean, `few_tilts`). Each move takes at most 4N + 6 tilts, from every resting place of its first position. Only the last tilt changes the stripe. For the puzzle with all moves and N from 2 to 7, this tray needs exactly this number in the worst case (computed).

**3. Size** (Lean, `size_of_tray`, `door_iff`, `only_doors`). The tray has 10N - 1 by 8N - 1 cells without the outer walls. It is the same tray for all puzzles with N positions, except for one cell for each ordered pair of positions. This cell, the door, is open exactly when the puzzle has the move.

**4. The ball adds nothing beyond one latch** (Lean, `tray_small`). The tray plays like a finite mechanism. The box of sliding solids with one latch in `OneLatch.lean` plays every finite puzzle too. So both play the same puzzles. This comparison is written and not joined in Lean.

**5. Pushed by hand** (Lean, `hand_reverses`). Take any tray and any painting, and let the ball go from a cell to the next one and stop anywhere. If this is a puzzle, all its moves can be reversed.

**6. Which puzzles a flat tray plays by hand** (written). A finite flat tray with a ball pushed by hand plays a puzzle that can be reversed exactly when the graph of the puzzle has a finite planar emulator. That is a finite planar graph H with a map onto the graph of the puzzle such that the neighbors of each vertex v of H go onto all neighbors of the image of v, and to nothing else.

**7. How small can it get** (written). If all puzzles on N named positions use trays with the same outline and the same painting, the outline has at least N(N - 1) cells. So the order N^2 is right.

**8. No constant number of tilts** (written). If a position has D moves, one of them needs at least log3(2D/3 + 1) tilts from some resting place. In a tray with d dimensions the base is 2d - 1. So a third dimension does not give a constant either.

## Why it works

Here is the tray for three positions and the moves 0 to 1, 1 to 2, 2 to 0 and 1 to 0. A number is a resting place of that position, a blank is an open cell without rest, `#` is wall.

```
###############################
#####0   0#####################
##### ### #####################
###1           1###############
### # ### ##### ###############
#2                   2#########
# # # ### ##### ##### #########
# # # #2 2###2# ###2# #########
#2     2# #2 2# #2 2# #2 2#####
### # #2   2#2   2#2   2# #####
### # ### ##### ##### ### #####
### # #1 1###1# ###1 1### #####
###1   1# #1 1# #1 1# #1   1###
##### #1   1#1   1#1   1# # ###
##### ### ##### ##### ### # ###
##### #0# ###0 0###0# ### # ###
#####0 0# #0 0# #0 0# #0     0#
#######0   0#0   0#0   0# # # #
######### ##### ##### ### # # #
#########0                   0#
############### ##### ### # ###
###############1           1###
##################### ### #####
#####################2   2#####
###############################
```

Each position p has a **lane**, three cells high. Each position q has a **shaft**, a straight corridor from top to bottom. Both ends of the shaft belong to q. The ball rolls across a shaft without stopping, since a crossing has no wall in the way.

Look at a **door**. Behind it, the ball stops inside the shaft of q, because there is a wall on the far side. It is still at the height of the lane of p. Up and down both lead to an end of the shaft, and so to q. Left leads back to p. Coming back up or down the shaft the ball passes this spot and does not stop. That is the one-way move.

The second trick is the **fork**. A place where up leads to a door and down leads on can't be reached again by going back. This is no problem when the lane is a round trip. After the last fork the ball goes around the outside of the tray, by the foot and the top of the shaft of p, and returns to the start of the lane. So each resting place of p leads to each door of p.

The proof in Lean rests on one fact. The stripe depends on the height only, so a tilt to the left or right never changes it. A tilt up or down stays in one corridor, and only the shafts leave a lane. All positions of walls are linear in N, p and q.

**Proof of 6.** Given a tray, join neighboring cells of the same color to one region. Regions and their contacts form a planar graph H. Each region of p touches regions of exactly those positions to which p has a move, because from every cell of it these are the plays with one change. Conversely, draw the planar graph H on fine square paper. Make each vertex a connected patch of open cells and each edge a corridor with walls on both sides, half in the color of each end.

Seven positions with a move between any two have no such H. Every vertex of H would have six different neighbors, but a planar graph without double edges always has a vertex with at most five. For six such positions there is one, the icosahedron with opposite corners in the same color.

**Proof of 7.** With fixed outline and painting the open cells decide the puzzle. There are 2^(N(N-1)) puzzles on N named positions. If the painting may change with the puzzle, each cell has at most N + 1 states, and the same count gives N(N - 1) / log2(N + 1) cells.

**Proof of 8.** At a resting place the ball leans on a wall in the direction in which it came. So at most three tilts move it. With T tilts it reaches at most 3 + 9 + ... + 3^T places, and D of them must lie in different positions.

## What was known

- Fekete, Friemel, Kramer, Reinhardt, Rieck and Scheffer, [Tilt Automata](https://arxiv.org/abs/2603.02796), 2026, section 4. One ball in a flat tray of quadratic size follows any finite automaton with two letters, with four tilts for each letter. They show that other rows of tilts from one marked cell to another add nothing. Read: section 4 in extracts. The tray here differs in what it counts. All resting places matter, a position may have any number of moves or none, and the number of visible changes is exact.
- Becker, Demaine, Fekete, Lonsford and Morris-Wright, [Particle computation](https://arxiv.org/abs/1712.01197). Many balls under the same tilts compute. Only the abstract was read. Here a single ball is used.
- [Three tilts for each arc](../tilt/tilt_three.md), [four tilts](../tilt/tilt_degree.md) and [the room needed](../tilt/tilt_bound.md) treat trays where the start cell is known and each position has few moves.
- Chimani, Derka, Hliněný and Klusáček, [How not to characterize planar-emulable graphs](https://arxiv.org/abs/1107.0176), 2011. This gives the definition of an emulator, and that seven linked vertices have none. Rieck and Yamashita, [Finite planar emulators](https://arxiv.org/abs/0812.3700), 2008, found graphs with an emulator that many did not expect. Which graphs have one is not settled.

- [One ball and a punched card](../../proofs/BallCard.lean) does the same job with falling instead of tilting. The ball is pushed by hand along lanes in an upright box and falls through the holes of a card. A lift brings it up again. The card is the table of moves, and each move is one fall. Lean has its solids, and the theorem is unfinished there. A program checked it for up to four positions. Here nothing moves but the ball, and in return a move can take 4N + 6 tilts. [A card with one loose bar](../universal/punched_card.md) does it for sliders, when every move can be taken back.

A targeted search found no earlier source for theorem 1 in this form, and none that links emulators to trays. That is not a proof that none exists.

## What is not covered

**A quick hand breaks the rules.** The ball has to rest before the next tilt. Each lane crosses every shaft. A player who changes the tilt while the ball passes such a crossing gets into the shaft without a door. Even with all doors closed, one tilt that is changed on the way then leads from every position to every other one (computed for 2 to 6 positions). So the tray needs a player who waits until the ball rests.

The ball fills one cell. Bouncing, friction and diagonal tilts are left out. Real cells for a round ball with some play are in [the solid tilt maze](../tilt/tilt_solid.md), for mazes in space. The tilts inside a position are not counted as moves of the puzzle. The tray is large: for ten positions it has 99 by 79 cells.

## For a designer

- **The side pocket on a through corridor.** Let the ball enter a straight corridor from the side and stop against the far wall. Then it can leave along the corridor in both directions, and never come back the same way. This is a one-way gate without a moving part. It only needs walls.
- **Crossings are free.** With sliding by hand a flat maze has to go around. With rolling, two corridors may cross anywhere, as long as each tilt is held.
- **To try:** make the doors exchangeable. One base tray and a handful of plugs give every puzzle with N positions. With N = 4 that is a tray of 39 by 31 cells with twelve doors.

## Open

- **A tray that is safe against a quick hand.** First step: forbid crossings of corridors and see which puzzles are left.
- **How few tilts for each move in a flat tray?** The bounds are about log3 N and 4N + 6. First step: replace the round trip through all forks by a branching tree of forks, whose leaves all have a way back to the root, and check whether the shafts still fit in order N^2 cells.
- **How small can the tray be for N = 3?** First step: search all small trays by computer for the puzzle with the moves 0 to 1, 1 to 2 and 2 to 0.

## Second reading

| Claim | Verdict |
| --- | --- |
| 1, `one_ball` | Right. A tray can be at most one puzzle in this sense, so the statement says something. Every resting place and every tilt is covered. |
| 2, `few_tilts` | Right. The exact numbers 14 to 34 for 2 to 7 positions with all moves were computed again. |
| 3, size and doors | Right. |
| 4, `tray_small` | Right. The comparison with the latch box was marked Lean and is only written. |
| 5, `hand_reverses` | Right, for every tray and every painting. |
| 6, planar emulators | The proof was followed and holds, for finite trays. |
| 7, 8, bounds | Right. For trays with one marked cell for each position, [room in tilt mazes](../tilt/tilt_bound.md) gives order N^2 already for two moves at each position. |
| Full tilts | The note named the quick hand in half a sentence. It breaks every rule of the tray, so it now stands at the top. |

The Lean file got one more sentence on this in its header. It was run again after `Motion.lean` and uses only the three usual axioms. The program in `lab/` passes its tests.

# The box of plates and rods still works when every part may turn

Status: written proof without a second reading. The logical last step (Step 4) is in Lean, as `settled_play` and `settled_route` in [SettledPlay.lean](../../proofs/SettledPlay.lean). The geometry (Steps 1 to 3) is on paper. [free_motion_box.py](../../lab/free_motion_box.py) tests it by sampling poses of small boxes.

## The result in plain words

[PlatesOnRods.lean](../../proofs/PlatesOnRods.lean) builds a closed box of loose solids for every list of rules. There is one flat plate for each two-place piece and one rod for each rule. Lean proves that the plays of the box are the solutions of the puzzle when every part only slides. That file leaves turning open, because a rod is thinner than its windows and has room to tilt.

Here every part may move freely in space. It may slide, turn, tilt and wobble, and all parts may move at the same time. If the gaps are small enough, nothing new becomes possible. The plays are still exactly the solutions, with the same number of visible moves. The box and the number of parts do not change. The size of the allowed gap is explicit. It is one cell divided by a fixed multiple of the size of the box.

## Setting

There are N plates and M rods, with N and M at least 1. A cell has side 1. The walls fill everything outside the hollow. All shapes are those of `Plan.hollow`, `Plan.plate` and `Plan.rod` in the Lean file. A rule is a list of one, two or three choices. A choice names a plate and one of its two positions. The rule holds when at least one choice is met. Some of the plates are visible and show the pieces of the puzzle. The others are hidden. The puzzle is the one that the rules describe: a position of the visible pieces is legal when some setting of the hidden pieces satisfies all rules, and a move changes one visible piece. As in `rules_box` we assume that hidden moves do not get stuck, which is the condition `SamePuzzle` there. It holds when no piece is hidden, and it holds for the rules that `circuit_box` and `every_box` produce.

**Trimmed shape.** For a closed solid B and e > 0 let B[e] be the set of points of B whose distance from the outside of B is at least e.

**Print with looseness e.** Every moving part B is replaced by a closed solid B' with B[e] ⊆ B' ⊆ B. The walls W are replaced by W' with W[e] ⊆ W' ⊆ W. Nothing else is asked of B' and W'. So the surfaces may be rough, and each part may have its own error.

**Free motion.** A pose of a part is a rotation and a shift, so it is an element of SE(3). A motion gives every part a pose that depends continuously on time. It is legal when at every time the interiors of all parts and of the walls are pairwise disjoint. Touching is allowed.

**Full arrangement.** All parts have their drawn direction and stand at whole places, without overlap. These are the arrangements of the Lean theorem.

**Visible move.** Let Y(t) be the shift of the centre of a plate along the y axis, so that Y = 0 and Y = 1 are its two places. The label of a plate starts as its place in the first arrangement. It changes to 1 when Y reaches 2/3 and to 0 when Y reaches 1/3. A change of the label of a visible plate is one visible move. Playing back and forth inside one third of a cell is not a move. By uniform continuity a motion on a closed time interval has finitely many moves.

## Theorem (written proof)

Let D = 8M + 3N + 9 and let 0 < e ≤ 1/(400 D). Take any print with looseness e of the box of a list of rules. Let a and b be full arrangements that show the positions x and y of the visible pieces. For every k the following are equivalent.

1. There is a legal free motion from a to b with exactly k visible moves.
2. The puzzle has a solution from x to y with exactly k moves.

Moreover, at every time of every legal free motion that starts at a full arrangement, the labels of all plates form a legal setting of the rules.

**Size.** A puzzle whose legal positions are decided by a circuit with g gates on n switches has such a box with at most 37n + 40g + 19 parts, by `circuit_box`. The gap 1/(400 D) is then at least a constant divided by n + g.

## Proof that a solution gives a motion

By `rules_box` a solution with k moves gives a play of whole slides with exactly k visible slides. By `step_slides` in [GridMotion.lean](../../proofs/GridMotion.lean) every arrangement on the way of a slide is legal for the full shapes. A print is contained in the full shapes, so the same motion is legal. Each visible slide changes one label once.

## Proof that a motion gives a solution

Fix a legal motion that starts at a full arrangement. The open sets of points at distance more than e from the outside of each solid are contained in the interiors of the printed solids. So they stay pairwise disjoint. All estimates below use only this. Note that e ≤ 1/8000, because D ≥ 20.

The plan has four steps. Plates can hardly turn. Rods can roll about their own axis but can hardly tilt. Then at every time every rule has a plate that stands near the right end. Finally a counting step turns this into a solution.

Steps 1 and 2 use the same scheme. A list of closed conditions holds at the start. Whenever the conditions hold, they hold with strict inequality. So the set of times up to which they hold is open and closed in the time interval, and it is the whole interval.

### Step 1. Plates

Plate i is a slab with sides X = 8M + 2 + i, 1 and Z = 5 + N − i along x, y, z. It has holes, but all eight corner cells are solid. Its chamber is a box with sides X, 2 and Z. So the plate fills the chamber in the x and z directions. Let R be its rotation matrix. Consider the eight points of the plate at distance e from the three faces of a corner.

*Conditions.* The numbers |R12|, |R13| are at most 1/(4X). The numbers |R31|, |R32| are at most 1/(4Z). The diagonal entries are positive. Each of the eight points is within 1/4 of the segment on which it moves when the plate only slides between its two places.

Within 1/4 + e of these segments the hollow is just the chamber. Windows are at least 2 cells away from the side walls of the chamber, and the next chamber lies behind a wall of thickness 1. So each of the eight points has distance at most e from the chamber.

The eight points span a turned box with sides X − 2e, 1 − 2e and Z − 2e. Its extent along x is at most X + 2e. Write a = |R12| and b = |R13|. Since R11 ≥ 1 − a² − b²,

(1 − a² − b²)(X − 2e) + a(1 − 2e) + b(Z − 2e) ≤ X + 2e.

With Xa² ≤ a/4 and Xb² ≤ b/4 this gives a(3/4 − 2e) + b(Z − 1/4 − 2e) ≤ 4e, so a + b ≤ 6e. In the same way the extent along z gives |R31| + |R32| ≤ 6e. The rows and columns of R are unit vectors. Hence R21² ≤ a² + b² and R23² ≤ R31² + R32². So all entries off the diagonal are at most 6e, and the diagonal entries are at least 1 − 72e².

The extents also show that the centre of the plate is within 3e of its drawn x and z coordinates and that Y lies in [−3e, 1 + 3e]. Let g be the pose of the plate and s the pure slide by Y along y. For every point p within 1 of the box of the plate, each coordinate of g(p) − s(p) is at most 6e(X/2 + Z/2 + 7/2) + e + 3e, which is at most 4eD. The same bound holds for the inverse poses. In particular the conditions hold strictly, because 6e < 1/(4X) and 6e < 1/(4Z).

### Step 2. Rods

Fix a rod. Use the lane coordinate x measured from the left edge 8r of its lane. The full rod consists of these boxes.

| Piece | x | y | z |
| --- | --- | --- | --- |
| core | [2, 3] | total length ℓ = 3N + M + 2 | [0, 1] |
| front crossbar | [2, 5] | [−1, 0] | [0, 1] |
| arms, one row in each wrong layer | [0, 5] | one cell | [0, 1] |

The front crossbar stands in the front room [2, 6] × [−1, 0] × [0, 2]. In front of this room (y below −1) and behind it (y from 0 to 1) the wall is solid except for the window [2, 4] × [0, 2]. So the crossbar fills the room along y, and it is held between two parallel faces wherever x ≥ 4.

Let n be the image of the direction y under the rotation of the rod, and σ = √(n_x² + n_z²). Write the rotation as a roll by an angle θ about the y axis followed by the shortest rotation that takes the y axis to n. Let p be the image of the point P = (4.5, −1/2, 1/2) of the rod. The planar map Π sends (u, w) to (p_x, p_z) plus the vector (u − 4.5, w − 1/2) turned by θ. The true image of the point (u, v, w) differs from (Π(u, w), v) as follows.

- In the xz plane by at most |v + 1/2| σ + 5σ².
- Along y by at most 5σ + |p_y + 1/2| + ℓσ².

*Conditions.* n_y > 0, σ ≤ 1/100, |θ| ≤ 21°, |p_y + 1/2| ≤ 0.07, and the four points (2 + e or 5 − e, −1/2, e or 1 − e) of the crossbar have images with x in [1.9, 6.1] and z in [−0.1, 2.1].

**The roll is less than 21°.** By the conditions the four points have y between −0.6 and −0.4. So they have distance at most e from the front room, and z lies in [−e, 2 + e] and x in [2 − e, 6 + e]. The planar map changes them by at most 2.6σ² ≤ 0.0003. The height of the turned rectangle gives

3|sin θ| + cos θ ≤ 2 + 5e + 0.0006 < 2.002.

The left side increases on [0°, 21°] and is more than 2.008 at 21°.

**The right part of the crossbar lies between the two faces.** The width of the turned rectangle is at least 3cos θ + |sin θ| − 3e ≥ 3 − 3e, because this function is concave and its values at 0° and 21° are 3 and more than 3.15. Its left end is at least 2 − e − 0.0003. Its right end is at most p_x + (cos θ + |sin θ|)/2 ≤ p_x + 0.647. So p_x ≥ 4.35.

**The tilt is at most 9e.** Let Δ be the disc of radius 1/4 about P in the plane v = −1/2 of the rod. For q in Δ the points q ± (1/2 − e)(0, 1, 0) belong to the trimmed rod. Their images have x ≥ 4.35 − 0.25 − 0.006 > 4 + e. There the hollow near the room is just the room, so these images have y at most e and at least −1 − e. Hence the y coordinate of the image of q lies in an interval of length

1 + 2e − (1 − 2e)n_y ≤ 4e + σ².

But the y coordinate changes by 2 · (1/4) · σ over the image of Δ. So σ/2 ≤ 4e + σ² ≤ 4e + σ/100. This gives σ ≤ 9e. The same interval gives |p_y + 1/2| ≤ 3e. So all conditions hold strictly.

**Result.** Every point (u, v, w) of the rod has its image within 9eℓ + e ≤ 10eD of Π(u, w) in the xz plane and within 49e of v along y. So up to this error the rod moves like a flat figure in the xz plane. It can shift and it can roll by up to 21°.

### Step 3. At every time every rule has a plate near its right end

Take a rule that does not name one plate in both positions. Let its three choices be numbered 0, 1, 2, where a short rule repeats its choices. Choice k names the plate i(k) and its right end, which is Y = 1 or Y = 0. The other end is the wrong end.

**Claim.** At every time there is a choice k such that Y of the plate i(k) differs from its right end by less than 1/3.

Suppose not. For each k the rod has a row of arms in the wrong layer of plate i(k). The slab of the plate, slid by Y, overlaps this layer along y in an interval of length at least 1/3. Let y(k) be the middle of this interval. The rod points (u, y(k), w) with e < u < 5 − e and e < w < 1 − e lie in the trimmed rod, and their images stay within 49e of y(k). Let K(k) be the cross-section of plate i(k) in the xz plane. Suppose Π(u, w) lay in K(k) at distance more than 16eD from the outside of K(k). Move the image of the rod point back by the pose of the plate. By Steps 1 and 2 it moves by less than 15eD in the xz plane and by less than 1/6 − e along y. So it would be a point of the plate at distance more than e from its outside. Two trimmed solids would meet. This is impossible.

So the turned rectangle Π([e, 5 − e] × [e, 1 − e]) avoids all three cross-sections after they are trimmed by 16eD ≤ 0.04. In lane coordinates each cross-section contains a frame of thickness at least 1 around the hole [0, 6] × [0, 2]. In addition the following unit squares are solid.

| Plate | Solid squares in the hole |
| --- | --- |
| i(0) | [0, 1] × [0, 1] |
| i(1) | [5, 6] × [0, 1] |
| i(2) | [0, 1] × [1, 2] and [5, 6] × [1, 2] |

Together they fill the left column and the right column of the hole. What remains is a room of 4 by 2. Its diagonal is √20 < 5, so a bar of length 5 does not fit. The following lines make this exact with the errors.

Consider the discs of radius 0.45 about the points c(s) = Π(s, 1/2) for s from 0.5 to 4.5. They lie in the turned rectangle. The point c(4.5) is (p_x, p_z). By Step 2 the turned crossbar lies in the front room up to 0.001, so p_x is between 4.35 and 5.51 and p_z is between 0.49 and 1.51. So this point lies in the hole, more than 0.45 away from the trimmed frame. The disc moves continuously with s and avoids the trimmed frame, which is a closed ring of thickness at least 0.92. So every c(s) lies in [0.41, 5.59] × [0.41, 1.59]. If the first coordinate of c(s) were less than 1.2, its distance from the two trimmed squares on the left would be at most √(0.24² + 0.04²) < 0.45. So it is at least 1.2, and in the same way it is at most 4.8. Hence all c(s) lie in a rectangle with sides 3.6 and 1.18, whose diagonal is less than 3.8. But c(0.5) and c(4.5) have distance 4. This contradiction proves the claim.

### Step 4. Counting

By the definition of the labels, a plate whose Y is less than 1/3 away from an end has the label of this end. So by Step 3 the labels satisfy every rule at every time. A rule that names a plate in both positions is satisfied by all labels.

Look at a time at which labels change. A plate whose label changes at this time has Y = 1/3 or Y = 2/3. It is not less than 1/3 away from any end. So at this time every rule is satisfied by a plate whose label does not change. Therefore the changes at this time can be made one after the other in any order, and all settings in between are legal.

So the whole motion gives a list of legal settings of all plates in which one plate changes at a time. The visible part of this list is a solution of the puzzle with exactly one move for each visible move of the motion. This ends the proof.

## Test by sampling

The program builds the solids of two boxes, with three plates and one or two rods, and moves one part at a time in random directions, turns included, until it touches something. It trims every part and keeps the walls exact. At the gap of the theorem and at gaps of 0.01 and 0.03 cells it visited between 20,000 and 86,000 poses for each box. Every rule had a plate near its right end in every pose, and no illegal setting was shown. The largest entries of a plate rotation were about 1.6 e, and the largest tilt of a rod was about 1.5 e. At the gap of the theorem rods rolled by up to 20.4 degrees, which agrees with the value of about 20.8 degrees at which 3 sin θ + cos θ = 2. At gaps of 0.06 cells and more the statement of Step 3 fails in the samples. So the true limit for these small boxes is far above the proved one. Sampling can find an error. It cannot prove the theorem.

## Why the three cheapest tricks fail

- **Several parts at once.** Step 3 speaks about one moment and about all plates together. It does not ask how many parts are moving.
- **A plate left half way.** A half pushed plate stands in both of its layers. It stops the rod in both, so it helps no rule.
- **A rod that rolls.** The rod really can roll by about 20 degrees, also in the tight box. The hole that remains when all three plates are wrong is too short for the arms in every direction.

## What is not shown

- The gap is very small for real prints. For 20 parts and cells of 10 mm the theorem asks for less than one thousandth of a millimetre. The bound is small because the front crossbar is short and the rod is long, so a small play at the crossbar is multiplied by the length of the rod. A longer crossbar and thicker rims on the plates would help. This is not worked out.
- The constant 400 is not optimized.
- The number of steps in which hidden plates and rods move is not counted.
- Friction, jamming, weight and strength are not treated. A wide thin plate may jam in practice.
- Assembly uses the cut of `box_opens`. How the cut is closed again is not treated.
- A move can always be undone. One-way moves need another cause, see `falling_latch`.
- Loops in the space of poses are not compared here. [The limit of small clearance](small_clearance_limit.md) compares the whole space with the tight one.

## Earlier work

See [the limit of small clearance](small_clearance_limit.md). The part shapes and the sliding theorem are those of the Lean files named above.

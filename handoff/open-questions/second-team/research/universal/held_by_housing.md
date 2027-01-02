# Bars held by the housing alone: turning made harmless by design

Status of this file: draft. The capture lemma is in Lean for one bar in its channel (`capture` in [HeldByHousing.lean](../../proofs/HeldByHousing.lean)). The program [held_by_housing.py](../../lab/held_by_housing.py) agrees with the constants and finds no fault in three small crossbars. The crossbar argument and the statement on shape are outlines on paper and have no full proof.

## Idea

Every moving part is a long bar in its own straight channel in the fixed housing. No moving part holds another one. So the poses of one bar, taken alone, form a thin tube around a line of pure slides.

## Draft of the capture lemma

A bar is a box L x a x b with L >= a >= b. Its channel has the cross-section (a+e) x (b+e). Let r = (r1,r2,r3) and q = (q1,q2,q3) be the second and third row of the rotation matrix R. The box fits for some shift exactly when

    L|r1| + a|r2| + b|r3| <= a+e   and   L|q1| + a|q2| + b|q3| <= b+e.

(These are the widths of the turned box in the two cross directions.) Since q is a unit vector, |q3| >= 1 - q1^2 - q2^2. So L|q1| + a|q2| <= e + b(q1^2+q2^2). While |q1|, |q2| <= 1/2 this gives L|q1| + a|q2| <= 2e, which is far from 1/2. So a continuous motion from the right pose never leaves this part. The same step for r, with r orthogonal to q, bounds L|r1| and a|r3|.

With L >= 4a, a >= b, e <= a/100 this gives tilt at most about 1.05 e/L, roll at most about 1.05 e/a, and every point of the bar (also of teeth up to a/2 high) stays within 1.25 e of its place in a pure slide, in each coordinate. The allowed clearance does not shrink when L grows.

## Draft of the crossbar

Unit = the distance between two stops. Variable bars lie in the lower layer along x (stops 0, 1). Clause bars lie in the upper layer along y (stops 1, 2, 3). In the crossing cell of variable v and a clause in which v occurs as literal k, one tooth on each bar forbids exactly the rectangle "clause bar strictly within one unit of stop k and v not at its good stop". Tooth of the variable bar: 1/4 long in x, 1 wide in y. Tooth of the clause bar: 1 wide in x, 4/5 long in y. Side gap at the stops g = 1/10. Tooth height 2/3, layer gap 1.

With position error d per bar and coordinate, the teeth surely collide inside a rectangle shrunk by g+2d and surely miss outside one shrunk by g-2d. Readings (last stop reached within g+2d) then follow the rules one legal move at a time, also when several bars move at once.

## Draft of the shape statement

Stage 1: slide every bar toward its nearest stop by a fixed monotone map (tilts are kept). Stage 2: undo the tilts along the path polar((1-s)I + sR). Both keep all parts apart. So the free motion space has the homotopy type of the cube complex of the rules (corners: legal states, edges: legal moves, cubes: sets of independent moves).

## Known gap in the rules

With three stops in a line, a clause bar cannot go from stop 1 to stop 3 without literal 2. Repair: use only clauses whose outer literals are never both needed for a swap ("protected OR"), or use two bars p, q per clause on a ring: p=0 needs l1, p=2 needs l2, q=0 needs l2, q=2 needs l3, and (p,q)=(1,1) is forbidden.

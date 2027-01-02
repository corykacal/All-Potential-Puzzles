# When stopping partway never unlocks a turn

DRAFT. The general theorem and the cube are checked by Lean. The table below still has to be compared with the program.

## Setting

A ball is cut by circles. Cut i has an axis a_i through the center and a depth. Its cap is the part of the ball beyond the cut. A cap can turn about its axis by any angle when no piece lies partly in it. Caps reach at most to the middle. A cut through the center is counted twice, once for each end of its axis. Two cuts cross when their circles meet in two points. **No nesting:** two caps about different lines cross or have nothing in common.

**Stop lemma.** Turn cap i from the start by an angle. A cut j that crosses cap i is then free of pieces exactly when the turn carries some cut k onto cut j. Proof: the arc of cut j inside cap i must be covered by finitely many turned arcs. Two different circles meet in at most two points, so one turned circle contains a piece of the arc and hence is circle j.

Two cuts that cross cap i are **of one kind** for i when some turn about a_i carries one to the other, that is, when they have the same depth and the same distance from a_i. A turn of cap i is a **whole turn** when it carries the cuts inside cap i to cuts.

**Closed:** for every i, a turn that carries a crossing cut to a crossing cut is a whole turn.

## Results

1. (lean) In a closed system with stops at any angle: when two turns that meet are both open, the cuts inside both are where they started. Every position with all cuts in place is reached by whole turns alone, in no more moves.
2. (lean) The condition is exact. If it fails, one partial turn from the start opens another turn with the cuts moved.
3. (written) Test: closed means that around each cap every kind of crossing cut is equally spaced all round, and all kinds have the same number n_i. Then the whole turns are the multiples of 360/n_i degrees.
4. (lean) Six face cuts of a cube in a ball, at real angles: closed, whole turns are the quarter turns.
5. (to be computed) List of the systems with the symmetry of a prism, tetrahedron, cube, dodecahedron.
6. (written) Closed systems need not be symmetric as a whole: four equal caps in a row on a great circle, spaced by an angle with cosine 3/5. The half turns of the two inner caps generate an infinite group.
7. (written) An opened turn need not lead to a new arrangement: three caps of equal depth about x, y, z.
8. (written) With nesting the criterion for single turns is not enough. Two stops together can open a cut that neither opens alone.

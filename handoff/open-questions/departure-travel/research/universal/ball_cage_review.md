# Second reading of the ball in the cage

**Question.** Does the proof in [ball_cage](ball_cage.md) hold, that two loose parts that can turn in space keep every budget on raw travel exact, with one contractible family of plays for each affordable solution?

**Answer.** Yes, after one repair. The written bound on the turning angle was too weak for the blunt front end of the thick stem when the graph is large. A sharper bound with a short proof closes the gap for every size. All other steps hold, some with small changes of wording. The repairs are now in the note.

Status: Theorems 1, 2, 3 and Proposition 4 of the note: reviewed. Sharper angle bound (Lemma C+ below): written. Places of the ball in the maze (`proofs/BallMaze.lean`) and the collision checks and prices (`proofs/BallCage.lean`): Lean-accepted. Stem and moves for the actual maze in Lean: unchecked, only on paper.

## Verdict for each step

| Step | Verdict |
|---|---|
| The block, the ball part and the enclosure are connected | holds |
| Lemma A, growth of the extents of a cube | holds. The sign cases and the constants 0.61 and 0.49 were recomputed |
| Lemma B, turning back about an inner point | holds at every angle up to 1/4, for every axis, because the axis stays fixed while the angle shrinks |
| Lemma C, a play never leaves M | holds. Openness uses only that both cubes are solid near their eight vertices and that every opening is far from the vertices |
| Lemma D, only the trays and the maze can be touched | holds after a repair, see below |
| Theorem 1, untwisting | holds. The remark about any maze needs the extra condition that the stem stays clear. It was added |
| Moves (a) to (d) | hold. An earlier form of (a) and (b) went up to q_x = L-2, where a ball of radius above 1 reaches past x = L-1. The bound L-3 now in the note is enough for all uses |
| Deformation to N*, steps 1 to 4 | holds. Each step fixes x, stays in the boxes, fixes its image and agrees with the identity where its range ends |
| Sections of N* | hold, by hand and by an independent program |
| Theorem 2, reduction, cover, choice C, contraction | holds. Pieces of C in a strip should be given duration abs(x-A) instead of their length, because continuity of the length would need a further argument. This was changed |
| Price c_d = (233d+2)/10 | holds |
| Theorem 3, contact forbidden | holds |
| Proposition 4, unrestricted turning | holds |

## The repaired step

**The gap.** The stem has half-width D from distance 20 on. Lemma D needs this thick part to stay in front of the maze, that is at x < -2 in block coordinates. The note argued with the angles 2D/k_1 + 2D/k_2 = 0.015. The front end is flat and reaches sqrt(2)D off the axis. With the angle 0.015 its corner could be as far back as 12.1 - 19.99 + 0.0212D. This passes -2 as soon as D > 278, that is for n+m >= 60. So the written argument covered only smaller graphs. There is no actual collision.

**Lemma C+.** In M the first part turns by less than 0.036/D and the block by less than 0.0006/D.

*Proof.* Let a cube of half-width k turned by t <= 1/4 about the unit axis n lie in a tray of sides 2k + r_1, 2k + r_2, 2k + r_3. The extents in direction i add up to 2k g_i(t), so g_i(t) - 1 <= r_i/(2k). Lemma A gives g_i(t) - 1 >= 0.61 s_i t with s_i^2 = 1 - n_i^2. For two directions i and j, s_i^2 + s_j^2 = 1 + n_l^2 >= 1, where l is the third index. So one of s_i, s_j is at least 1/sqrt(2). If r_i and r_j are both at most r, then t <= sqrt(2) r/(1.22 k).

For the first part k = 400D. The tray leaves r = L+2eps = 12.1 in x and 2eps in z, so t <= 12.1/(345D) < 0.036/D. For the block k = 200D. The tray leaves 2eps in x and in y, so t <= 0.1/(172D) < 0.0006/D. QED

**The front end.** Let S be the rotation of the first part seen from the block. Its angle is at most 0.037/D. A point of the thick part is (-c, b, b') with c >= 20 and abs(b), abs(b') <= D in the coordinates of the first part. Its x-coordinate in the block is q_x - c S_11 + S_12 b + S_13 b'. Here q_x <= L+2eps = 12.1 by Lemma B, because turning the block back about the ball center does not change q and ends with q = v - u. Further S_11 >= cos(0.037/D), and S_12^2 + S_13^2 = 1 - S_11^2, so the last two terms add at most sqrt(2) D sin(0.037/D) < 0.053. The result is below 12.1 - 19.99 + 0.06 < -7.8. QED

**What the bound says about the device.** As D >= 44, both parts turn by less than 0.00085 radians, a twentieth of a degree. They can turn about every axis at every registered pose, and no joint prevents this, which is the meaning of free turning in [free_plate](free_plate.md). But the turns are tiny, and the note now says so. The device could be made much smaller with this bound. That was not worked out.

## Why rotations cause no trouble for families

The space of all rotations has a loop that does not contract, so untwisting cannot be chosen continuously on all of it. Here it is needed only on rotations of angle below 1/4. There the logarithm is continuous, and the set is a ball, which has no such loop. Lemma C shows that no play from a registered seat leaves this set, since M is open and closed among the legal poses. The untwisting is one continuous deformation of M, applied to each pose of a play, so it acts continuously on every family of plays. It keeps v fixed, so it keeps V exactly and not only up to a small error.

Turned copies of the two cubes by a quarter turn also fit into the trays. They lie in other parts of the legal space and cannot be reached.

## The stem in the maze

With the sharper bound the thin stem is off its axis by at most 1/4 + 14.3 * 0.037/44 < 0.27 where it can meet the maze. The note allows 0.465, which the following check covers. In fact a square rod of half-width 1/2 passes.

Let the unit ball fit at q with -2eps <= q_x <= L+2eps, and let p be a point with -2 < p_x <= q_x and with p_y, p_z within 1/2 of q_y, q_z. Then p is in the removed region.

* If q_x < h, then |q_z - 4s| <= 1/4 for a state s, and the diameter of the ball in direction y gives -eps <= q_y <= top+eps. So p is in groove s, since 3/4 < h and 1/2 + eps < h.
* If q_x >= h, the diameter in direction y lies in one lane, and |q_y - 4e| <= eps. So |p_y - 4e| <= 0.55 < w. For q_x <= L-1 there is a level s with |q_z - 4s| <= 1/4, and s is an end of e, because a slit is narrower than the ball. Then p is in the tunnel of e at s if p_x > 0, and in groove s if p_x <= 0. For q_x > L-1 we have 4i_e - eps <= q_z <= 4j_e + eps. For p_x >= L the point p is in the back corridor. For p_x < L either p_z is within 0.55 of an end level, and p is in that tunnel or groove, or p_z is strictly between 4i_e and 4j_e, and p is in the slit.

The height claim has a shorter proof than in the note. If q_z is farther than 1/4 from each level, there is a height z between two slabs with |z - q_z| < 4/5. The points (q_x, q_y + 3/5, z), (q_x, q_y, z) and (q_x, q_y - 3/5, z) are in the open ball, since (3/5)^2 + (4/5)^2 = 1. For q_x <= L-1 all three must lie in slits, which are open, have half-width 3/5 and are 4 apart. That is impossible. This is `level` in `proofs/BallMaze.lean`, and the statement about lanes is `lane`. They hold for all n, m and all edges, with coordinates in any rational unit.

## Checked by program

* `partial/ball_cage_review/check_poses.py`: 2,000 random captive poses for each of (n,m) = (2,2), (5,12), (100,300), (3000,10), (3,5000), most of them turned to the limit of the trays. The front of the thick stem was compared with the maze in all of them. The largest x found was -7.900, which is 5.9 in front of the maze. The other pairs that should never touch were compared in 200 of the poses for each graph and kept a gap of at least 48D. The thin stem was not part of this program. The largest products of angle and k were 6.1 for the first part (the bound is 14.4) and below 0.1 for the block (the bound is 0.12). The weak bound 0.015 would have allowed front ends at x = 27, 248 and 417 for the three large cases.
* `partial/ball_cage_review/check_sections.py`: for three graphs and two choices of ball radius and tray slack, about 1,530 sections at fixed x. The number of components always equals the number of intervals in the note, including the short dead ends at slits that pass a level. All sections have zero first and second Betti number. So every section is a union of pieces without holes before any deformation is applied.
* The tests of the note passed, and both Lean files compile with no axioms beyond the three standard ones.

## Not checked

* The source for the homotopy groups of the rotation group was not opened. The facts used are standard: the fundamental group has two elements and the third homotopy group is infinite cyclic.
* The literature search of the note was not repeated.
* The code of the shortest-path search was run but not read line by line. The proof does not use it.
* The exact shape of the sight slots is not given in the note. The proof needs only that they stay within |z| < k_2/4 and do not disconnect the outer shell.
* Assembly, strength and manufacture. The parts are linked, so the enclosure would have to be closed around them.

## Open steps

* Lean for the remaining part of the maze: the rod of half-width 1/2 and the four moves for the actual maze. `slab`, `band`, `level` and `lane` contain all that is needed, and what is left is a case check in linear arithmetic.
* A version that survives small errors in all faces. The note claims none.
* One common hand motion for each command, which separate lanes do not give.
* A smaller device, using Lemma C+.

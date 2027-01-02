> A second written check of the proof, not in Lean. The [index](../../index/theorems.md) gives the current status.

# Review: the geometry of one machine with four and six movers

Reviewed: [one_machine](one_machine.md) Sections 1, 3 and 4, that is Theorems 1 and 2 with their proofs, the decoder, the close-lift lemma and the controller. Also the steps these proofs take from other notes: the section "Four movers by ordering the stroke limits" of [fewer_selectors](fewer_selectors.md) with the two sections on ratios before it, the sections "How to open the mechanism" and "A single collapse at all small clearances" of [loose_path](loose_path.md), and the statement, hypotheses and rotation estimates of the hardware theorem in [ray_hardware](ray_hardware.md).
Not reviewed: the solid layout in "Joining the solids" of ray_hardware.md and the displacement banks it takes from track_dimension.md. They are used as stated. Theorem 3 and the planar price were reviewed before in [one_dial_review](one_dial_review.md).

## Verdict: SOUND AFTER WORDING REPAIRS

No theorem is false and no proof step fails. Four places need different words (W1 to W4 below) and three places need a sentence that the note leaves to the reader (S1 to S3). None changes a statement. The whole argument rests on the hardware theorem of ray_hardware.md as stated, whose solid layout has had one reading.

Suggested status: `one_machine_four` and `one_machine_six` become `reviewed`, with the limit "rests on the hardware theorem of ray_hardware.md, whose solid layout has one reading".

## The steps of Theorem 1

Terms are those of one_machine.md. K is the rule complex, Q the control complex with one vertex, λ: K → Q the label map, K0 and Q0 the two simplicial subdivisions, S the set of solutions of the displacement tests at zero trim, P the captive region, r0 the hardware retraction and r1 the collapse of spurs.

| Step | Verdict | Reason |
|---|---|---|
| λ is locally injective | SOUND | At a vertex the link of v maps into the link of the one vertex of Q. Edge ends go to command ends, and there is at most one outgoing and one incoming edge per command. Corners of 2-cells go to the corner with the same position in the same cell of Q. So the map of links is injective, and a cone neighbourhood maps injectively. Along an edge, the sheets of 2-cells are occurrences of that edge in boundary walks, and they go to different occurrences |
| K0 and Q0 are simplicial, λ is simplicial, injective on simplices, bijective on triangles | SOUND | Two barycentric subdivisions of a complex of triangulated cells are simplicial. λ is the identity on open 2-cells and every 2-cell of Q has exactly one 2-cell of K over it |
| The four-mover theorem applies to K0 | SOUND | Checked in the next table |
| S is K0 with finitely many closed spurs, each meeting the copy of K0 in one end | SOUND | Kind 12 ends at the registered vertex of mass t3 = 1, kind 23 at the one of mass t1 = 1. Off the copy, labels, the bad pair and the fraction are read from the pose, so spurs do not meet |
| r = r1 r0 with H satisfying rj = 1, H_0 = 1, H_1 = jr, rH_s = r, H_s j = j | SOUND | Checked identity by identity. On the second stage H_s = g_s r0 with g the collapse of spurs, and r1 g_s = r1, g_s j = j |
| The decoder in K and \|W\| ≤ length | SOUND after S1 | Each replaced piece climbs from height 0 to height m/4 and back, so it has length at least m/2, the longest shorter arc. Vertical projection does not lengthen paths below height H |
| κ and β are homotopic with ends fixed | SOUND | The vertical homotopy is constant where κ meets the 1-skeleton, so it glues with the homotopies in the closed disc |
| (ii), (iii), (iv) | SOUND after W1 | (iii) uses that reduced walks in K are homotopic with fixed ends exactly when they are equivalent in the edge-path groupoid |
| (v) | SOUND after W4 | The path theorem of departure.md needs only the five identities |

## The steps taken from fewer_selectors.md

The colours 1, 2, 3 are vertices, edges and triangles of K0. A pose passes the test of the pair of colours i, j when its displacement U_i − U_j is in the union of the allowed linear images. A forbidden pair is a pair of incomparable labels with both masses positive.

| Step | Verdict | Reason |
|---|---|---|
| A forbidden pair has at most one rival witness per allowed pair, with rational actual fraction s, rival fraction r and scale m | SOUND | Four distinct directions in space have a dependence unique up to scale, and witnesses that share a label or use one colour only contradict independence of three directions |
| Actual and rival lists of one pair of colours can be made disjoint | SOUND | The ratio argument of "Why the lists can be separated" is correct. Both kinds of coincidence are proper polynomial conditions |
| No concurrent lines of three different pairs of colours inside the triangle | SOUND | Concurrence means r12·r23 = r13. Making one determinant of pair 12 vanish, with all triples that contain a colour 3 direction independent, gives a point where the polynomial is not zero. This was not checked by program |
| t = τ/h(τ) is a homeomorphism onto a polyhedral surface | SOUND | On each small triangle the image is the triangle of the scaled vertices |
| The radial hull D_ij has largest total mass exactly ε_ij on each rival ray | SOUND | A point on the rival ray comes from the rival line, where h ≥ b_ij/ε_ij holds at every vertex of the cut line and so along it. Equality holds at the side. The hull of zero and a projected triangle meets a ray through zero in a segment from zero |
| Acceptance criterion h(τ) ≥ m·b_ij/ε_ij on the actual line | SOUND | The witness uses total mass m times the actual total mass b_ij/h |
| The ordered choice of ε12, ε13, ε23 and of the heights | SOUND | At a crossing of two actual lines no rival line passes, by disjoint lists for lines of one pair and by nonconcurrence for the third pair. So its height is the baseline H. A crossing on an actual 23 line has height at most max(H, 1/ε13) |
| Two forbidden pairs never pass together | SOUND | At a crossing with an actual 23 line that record fails; at a crossing of actual 12 and 13 lines the 13 record fails |
| A single forbidden pair passes on one initial interval from the opposite corner | SOUND | On an actual 12 line the inequality holds strictly at the corner and at every crossing and fails at the side; on an actual 23 line it fails from the first crossing on. h and b_ij are affine between consecutive crossings because the cut segments are edges of the triangulation |
| Pair 13 is never the only forbidden pair, and no spur lies on a side | SOUND | With v1 ⊂ v2 ⊂ v3 the pair 13 is comparable. On a side the only point of an actual line is its side end, where the height is 1 and 1 < m/ε_ij |
| The surface is cut out by unary tests with finitely many apices | SOUND | For x on the surface, the hulls from 2x of faces not containing x miss x, and the hulls of faces containing x lie beyond their outer planes inside their cones. Every ray from zero meets the surface once |

## The steps taken from loose_path.md and ray_hardware.md

| Step | Verdict | Reason |
|---|---|---|
| F^{-1}(0) is the registered set, and legal poses are F ≤ e or F < e inside the chart | Taken as stated | It rests on the solid layout |
| The captive region is open and closed in the legal space for small e | SOUND | F has a positive lower bound on the boundary of the chart |
| The straight collapse r, H_s in a triangulation with F affine | SOUND | With e below every positive vertex value some weight lies on zero vertices. r(H_s p) = r(p) because the zero part of the weights only changes scale. F(H_s p) = (1−s)F(p) |
| The largest displacement in the collapse tends to zero with e | SOUND | The weight on positive vertices is at most e divided by the least positive vertex value |
| The rotation lock | SOUND | At least four of 3M+1 banks are near one segment line. The upper bound 12KD_*α/L and the lower bound α/3 for P(U−I) are both correct, so L > 36KD_* forces U = I |
| The six tests meet the hypotheses of the hardware theorem | SOUND | Every convex piece of a test contains the common point of that test. U1, U2, U3, W1, W2 have ray certificates and C has two coordinate equalities |

## The steps of Theorem 2

| Step | Verdict | Reason |
|---|---|---|
| The new tests force W_i = t_i·w_{λ(v_i)} and forbid nothing else | SOUND | Coordinate i of every allowed difference is zero, so W_i has mass t_i. The three exclusions are proper, as the note says |
| The six-mover set S projects homeomorphically onto the four-mover one | SOUND | Continuous bijection from a compact set |
| The controller image m(S) is a copy of Q with finitely many arcs attached | SOUND after W2 | On the copy of K0 the reading is a function of masses and the labels λ(v_i), and it is injective. Kind 12 and kind 23 need λ(v1) ∈ λ(v2) false and true respectively, so no arc of one kind meets an arc of the other off their ends |
| Labels on a spur image do not form a chain | SOUND | Kind 12 by injectivity of λ on the triangle v3. Kind 23 by local injectivity at v1, as the note argues |
| c·m = λ·r1 on S and the estimate (*) | SOUND | The marker reading at r0(p) equals m(r0(p)) since orientations are nominal there, and the pose displacement in the collapse tends to zero uniformly |
| All seats share one controller pose, and standard plays have a controller trajectory fixed by the word and U3 = 0 | SOUND | A seat has C = (1,0,0), W1 = w of the one vertex, W2 = U3 = 0 |
| Close-lift lemma | SOUND | A locally injective map on a compact space is injective on all balls of some radius, by a Lebesgue number. The set of times with d_K < η equals the closed set of times with d_K ≤ η0 |
| Decoder on Q and \|W\| ≤ length β ≤ length κ | SOUND after S1 | As in K |
| Steps 1 to 5: W is legal from v to w and lies in the class of the play | SOUND after W3, S2, S3 | Details below |

## Wording repairs

**W1, the relation on legal words.** Section 1 says that equivalence allows "insertion and deletion of 2-cell boundary words where these are legal". Read literally this is wrong. Take states 0 to 7 and two commands a, b that form two commuting squares, 0→1→3 and 0→2→3 on the first, 4→5→7 and 4→6→7 on the second, and fill only the first square. The word aba⁻¹b⁻¹ is legal and closed at 4 but bounds no cell there, and the loop it labels at 4 is not null-homotopic. Replace by: *insertion and deletion of the boundary walk of a 2-cell of K, read from any of its vertices in either direction.* With this wording "equivalence" is the edge-path groupoid, as the note then says.

**W2, commands that label no edge.** "m j factors through λ and embeds Q" holds for the subcomplex λ(K). If some command labels no edge of K, its loop is not in λ(K). Replace Q by λ(K) in the paragraph on the controller image, or drop such commands from the list. Nothing else changes, because the decoder only sees points of λ(K).

**W3, characteristic map.** In step 2 of the proof of Theorem 2, "map that path to K by the attaching map of e" should read "by the characteristic map of e", the map from the closed model disc. The attaching map is its restriction to the boundary circle.

**W4, waits.** In (v) the set A has to be closed under adding initial and final waits **with linear rescaling of the active interval to any positive duration**, as in the path theorem of departure.md.

## Sentences to add

**S1, the feet exist.** On a maximal open interval (s,t) on which κ stays in one open 2-cell, κ lifts uniquely to the open model disc. Its height tends to zero at both ends. Near the end point κ(s) the points of the boundary circle that map within a small distance of κ(s) form finitely many disjoint short arcs, one around each preimage of κ(s). The angle of the lift is continuous, so it stays in one arc and converges. This gives the first foot, and the last foot in the same way.

**S2, short geodesics in K^1.** Step 3 joins ρκ_K(s) and κ'(s) in K^1 by a path of length O(η). Two points of K^1 at d_K-distance less than one quarter are joined in K^1 by a path no longer than their distance, because a short path between them stays below height H and vertical projection does not lengthen it.

**S3, the end tracks in step 5.** The homotopy from κ_K to κ' on [s,t] has end tracks of small diameter, because a compact polyhedron is uniformly locally contractible. The vertical track from κ_K(s) to ρκ_K(s), the connector of step 3 and this end track form a loop of small diameter, which is null-homotopic for small η. So the pieces of the homotopy fit together with ends fixed.

## What I checked independently

* Every identity of the combined retraction r = r1·r0 and of the combined deformation, from the formulas, including that r1 is constant along the collapse of spurs and that g_s fixes the copy of K.
* The classification of spurs from the definitions of fewer_selectors.md, including the heights at crossings and the case of a side, and the two lemmas of one_machine.md on labels of spur images.
* The price inequality in K and in Q, the homotopy from κ to β, and the five steps of the controller argument with the constants ε < min(η, 1/4) and η small against the edge length.
* The rotation estimates of ray_hardware.md and the collapse of loose_path.md.

No program was needed. The finite check lab/unified/A1_check.py covers one square and does not test the nonconcurrence condition; the generic argument for it is correct.

## Remaining doubt

1. The hardware theorem: the statement that at zero trim the legal set in the chart is exactly the registered solution set rests on the layout of "Joining the solids" and on the displacement banks of track_dimension.md. They were not read here.
2. The estimate (*) is proved for fixed trim rates and all small scales. The open box of independent trims keeps Theorem 1, not (*), as the note says.
3. Theorem 2 claims a controller trajectory that depends only on the word for standard plays of words. Inside a 2-cell the controller shows which cell is used, as the note says in its limits.

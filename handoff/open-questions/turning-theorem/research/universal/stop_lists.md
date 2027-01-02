# The full list of stops of a puzzle that turns (DRAFT, being written)

Status: draft. Statements and proof ideas so far.

Setting: a sphere (or a ball with cone cuts) is filled by finitely many rigid pieces. Turn i has a cap D_i with edge circle C_i. It is open when no piece crosses C_i. Any two circles cross in two points, or their caps do not overlap, or they share an axis.

1. **Finite.** The shapes at which two crossing turns are open, with every other open turn at a match, are finitely many. Known background: finite_motion_map gives finitely many cells. Elementary proof: along every maximal smooth run of cuts that is not a full circle, neighbors share a corner, so their relative position is one of finitely many. A full circle of cuts with no shared corner on its two sides can only slide, and in a reachable shape it keeps the relation it had after the last turn that touched it.
2. **Exact test.** Turn i by t is useful for a crossing turn j only if an edge of a piece inside D_i lands on C_j (a match). Then test every piece in D_i.
3. **Repair needed.** It is not enough to stop where another turn is open now. Turn j may cross two disjoint caps i and k, and both must be turned before j opens. So the list must keep every match, also when j is still blocked from elsewhere.
4. **Nested caps on different axes break finiteness.** A small cap inside a larger one can be left at any angle and carried away. Shapes then come in endless families.
5. Program: lab/stop_lists.py. Jumble Prism as a ball with cap radius 60 degrees: 268,618 shapes in fixed orientation, 134,542 with two crossing turns open, farthest 18 turns. Published counts for the solid (1,847 and 495 up to symmetry) belong to flat cuts and a body that is not round.

# A rope with a little slack is next to a finite puzzle, and it holds many bits

Status: theorems 1 and 3 to 6 are accepted by Lean, theorems 2 and 7 are written proofs. Read a second time, with repairs listed at the end. The place of this note among string, wire, hinges and paper is in [soft_parts.md](soft_parts.md).

Take a closed room with finitely many solid parts and ropes. The ropes have a thickness and a fixed length. They can lie in infinitely many shapes. With any slack at all, a finite mechanism lies between the exact one and the slightly looser one. Its moves can be reversed. So up to this slack a rope does nothing that sliding solids can't do. The finite mechanism may allow a play that the exact rope refuses, and whether an exact rope is always like a finite one is open. One rope of length L can hold a number of bits that grows like L. Hidden solids with a bounded number of places each can do this only if their number grows too. A ring on a rope even loses something. If the sign at the ring tells all that matters, it plays exactly the puzzles without a round tour.

**Lean** means accepted by Lean in [ThickRope.lean](../../proofs/ThickRope.lean), which builds on [Motion.lean](../../proofs/Motion.lean). **Written** means a complete proof on this page. Both written proofs have had a second reading.

## The theorems

**1. A finite mechanism in between (Lean, `finite_between`).** Let M be a part of a looser mechanism N. Let the states of M fall into finitely many cells, such that N can pass between any two states of one cell without a visible change. Then there is a mechanism F with at most one state per cell. F can do all that M can do, and N can do all that F can do, with the same number of visible changes. If the steps of M can be taken back, so can those of F. If N does nothing new between states of M, then M itself plays like a finite mechanism (`tolerant_small`).

**2. Ropes have such cells (written).** All lengths are in units of the rope's radius. Let 0 < ε ≤ 0.4 and let each rope have a length of at least 2. In the looser mechanism
- every rope has a radius of at least 1 - ε and a length between (1 - ε)L and L,
- every solid part and every wall loses a skin of depth ε,
- an end that is tied to a part may be up to ε away from its point,
- a sign may be shown while every point is within ε/2 of a place where it is allowed.

Then finitely many cells are enough. With theorem 1 a finite reversible mechanism lies between the exact one and the looser one.

**3. Without slack it can fail (Lean, `slack_needed`, and the ball below is written).** A mechanism with three signs exists that has finitely many cells in this sense and still does not play like any finite one. One ball in a closed room with infinitely fine walls can do it.

**4. A ring on a rope (Lean, `ring_on_rope`).** The rope comes out of a hole and is tied to the ring. It can be pulled out through at most L doors. The ring goes on with the rope behind it, or it goes back and the rope is pulled in. Only the sign at the place of the ring is seen, not the rope. Say that the ring plays a puzzle when these signs are its positions and the plays match, whatever way the rope lies. A puzzle is played by such a ring in a room with finitely many places if and only if

- it has finitely many positions, at least one, and they are all joined,
- its moves can be reversed,
- it has no round tour, which means three or more different positions in a ring of moves.

The rule that says where the rope fits does not matter. A thick rope that fits once into each place already gives all of these puzzles. Without the rope a ring in a room of corridors plays every finite connected graph. So the rope takes away exactly the round tours. A ring that can go around a post until its rope runs out is still a mechanism. But it is no puzzle of its signs, since the same sign then allows different moves.
**5. How much one rope holds (Lean).** With at most d doors at each place, a rope through L doors has at most (d + 1)^L states (`ropes_at_most`). If the rope is thick and all places look different, nothing that plays the same has fewer states than there are ways for the rope to lie (`every_rope_counts`). A room with n posts in a row has 3n + 1 places. With a rope through 2n doors, at least 2^n and at most 5^(2n) states are needed (`rope_memory`). In 2^n of them the ring stands at the same place (`same_place`).

**6. Tied at both ends (Lean, `tied_rope`).** A rope on a square grid passes each of n posts above or below. This gives 2^n ropes with the same ends. Each has at most 5n + 1 points and meets no point twice. No play turns one into another one, even if the rope may stretch without end and run through itself. The ropes lie in one plane and have different lengths, between 3n + 1 and 5n + 1 points. A rope of one fixed length has to keep the rest in a free corner of the room (written).

**7. Bits for each length (written).** At slack ε a rope of length L needs at most about 15 L/√ε bits, plus a term that grows like the logarithm of the room size divided by ε. Theorem 6 gives about L/20 bits from below. So for a fixed slack the memory grows in proportion to the length.

## Why it works

**The cells of theorem 2.** Describe a rope by a curve g(u) with 0 ≤ u ≤ L, where u is the length along the rope. It has radius 1 exactly when the distance from g(u) to g(v) is at least c(|u - v|), with c(t) = 2 sin(min(t, π)/2). This is the theorem of Boissonnat, Lieutier and Wintraecken for a single arc. It also follows that the second derivative of g has length at most 1.

Put two ropes into one cell only if they are never more than η = ε/2 apart at equal u. Let f be their difference and move the first one straight to the second one.

1. We have |f| ≤ η and |f''| ≤ 2. A step of length h = √(2η) gives |f'| ≤ 2η/h + h = 2√(2η), so |f'|² ≤ 4ε. This needs L ≥ 2h, which holds.
2. On the way the speed is the length of a mean of two unit vectors that differ by at most |f'|. So the speed is at most 1 and at least √(1 - ε). The length stays between (1 - ε)L and L.
3. The second derivative of a mean is still at most 1. Dividing by the square of the speed, the curvature is at most 1/(1 - ε).
4. Take two points with rope of length d between them. If d ≤ π(1 - ε), Schur's comparison with a circle of radius 1 - ε gives the distance that a rope of radius 1 - ε needs.
5. If d is larger, both points were at least 2 cos(πε/2) apart at the start, since |u - v| ≥ d. They lose at most 2η = ε. What is left is at least 2 - ε - π²ε²/4, and this is at least 2(1 - ε) for ε ≤ 0.4.

So every shape on the way is a rope of radius at least 1 - ε.

The placements of the solid parts in a bounded room form a compact set. Cut it into finitely many pieces such that two placements in one piece are joined by a motion that takes no point farther than ε/2 from its start. Then a rope and a wall, a rope and a part, or two ropes come closer by at most ε. Suppose two parts without their skins met at a point x. The ball of radius ε around the matching point of each part belongs to that part. At the start x lay inside both of these balls, so the two parts overlapped at the start. That can't be.

**Counting cells.** Mark points on the rope at distances of at most √ε. Write down in which small cube of side ε/7 each mark lies. Two ropes with the same list are at most ε/4 + ε/4 apart. Three marks in a row are nearly equally spaced on a line, with an error of at most ε. So two cubes leave fewer than 26³ < 2^15 choices for the next one.

**The ball.** Let the centre of a ball of radius 1 move in a plane along a compact set C. Let the room be the union of all unit balls with centre in C. A ball with its centre outside C does not fit, because its highest or lowest point is not in the room. Let C consist of corridors number n = 1, 2, 3 and so on that go to and fro between a left and a right zone, n times, and end in a third zone. Let them get thinner and pile up at a line. In corridor n the third zone is a number of changes away that grows with n. So no two corridors play alike. Any slack lets the ball pass through the thin walls.

**No round tour.** The rope remembers the way of the ring. On a round tour each position has two different neighbors. The rope comes from at most one of them. So the ring can go on to the other one with a longer rope, and this never ends. The rope has a fixed length, so it can't be.

**The posts.** Draw a line straight up from a post. Count how often the rope crosses it from left to right, and subtract the crossings from right to left. A jump over a square without a post keeps this number. It is 1 above the post and 0 below it.

For a real rope let the grid have a spacing of four radii and round the corners. Each post is a square of side 2 from floor to ceiling. The rope then has a length of at most 20n.

## What was known

- Ozawa, [Ropelength-Filtered Knot Spaces](https://arxiv.org/abs/2604.17905) (2026), treats one closed knot without a room. Lemma 6.16 uses the same straight motion and loses a thickness of order √δ, where δ also measures directions. Corollary 6.22 is the finiteness after relaxation. Question 6.28 asks for finiteness without it. Here the rope has ends, and a room, parts, signs, explicit numbers and a loss in proportion to the distance are added.
- Boissonnat, Lieutier and Wintraecken, [The reach, metric distortion, geodesic convexity and the variation of tangent spaces](https://pmc.ncbi.nlm.nih.gov/articles/PMC6777504/), Theorem 1, describes thickness by distances.
- [Geometric Constraints in Link Isotopy](https://arxiv.org/abs/2506.04442), Proposition 4.2, has infinitely many classes of an unknot with thickness and curvature bounded by one. There the length has no bound.
- Kim, Bhattacharya and Kumar, [Path Planning for a Tethered Mobile Robot](https://www.lehigh.edu/~sub216/local-files/tethered_robot_ICRA14_a2c0f.pdf), search the graph of places and cable ways for a cable of fixed length. They don't ask which graphs arise.

These papers were read in part through extracts, not in full. A short search found no earlier result for theorem 4 or for the count in theorem 5. A count of rope shapes at a given length may exist in the literature on lattice knots, which was not searched with success.

## What is not covered

- The curves in space of theorem 2 are not in Lean. Lean has the step from cells to a finite mechanism.
- Friction, stretching and stiffness are left out. A rope that is pulled in is assumed to follow.
- In theorem 4 the ring moves from place to place. In a corridor wide enough for two strands the rope could fold, and this is not treated.
- In theorem 6 nothing can be lifted over a post.
- An end that is also held in a fixed direction needs one more loosened angle.
- How many solid parts a rope replaces depends on their shapes. If m parts have at most k places each, theorem 5 asks for k^m ≥ 2^n. A single solid part with very many places is not excluded. The count for one flexible part is in [flexible_part.md](flexible_part.md). Strings without thickness are in [winding_string.md](winding_string.md).

## For a designer

The building block is a **ring on a reel**. One ring, one rope and one fixed plate with n posts hold n hidden choices. The ring can stand at the same place in 2^n ways, and the player finds the right one only by going back. Since a rope takes round tours away, every position has one shortest way in. A player can't undo a wrong turn by walking on, only by walking back.

A combination to try: a plate with posts, a ring on a thick rope, and one slider that the rope blocks as long as it runs on the left of post 1. The slider then reads a choice that was made long before, without any hidden rod.

## Open

| Question | First step |
| --- | --- |
| Can a rope in a room with finitely many flat walls have infinitely many classes when there is no slack? For closed knots this is Question 6.28 of Ozawa. | Take a rope of the exact shortest length between two clamps in the plane and list its shapes. |
| Which puzzles does a ring play when two strands fit into a corridor and the rope may fold there? | Count each corridor up to two in the model of theorem 4 and search rooms with at most five places. |

## Second reading

Every definition and main statement was compared with this note, and the file was run again. It has no gaps and uses only the three usual axioms. The program `lab/soft_parts.py` listed all ropes past one, two and three posts as in theorem 5. There are 5, 15 and 35, all of them can be told apart by play, and 2, 4 and 8 of them end at the far place.

| Claim | Verdict |
| --- | --- |
| 1 `finite_between`, `tolerant_small` | Right. The finite mechanism is not claimed to be the rope. It can do all that the rope can do, and the looser rope can do all that it can do. |
| 2 cells of a rope | Right. All five steps and the bound 0.4 (from 4/π², about 0.405) were checked again. |
| 3 `slack_needed` and the ball | Right. |
| 4 `ring_on_rope`, `no_loop` | Right after repair. The text did not say that only the sign at the ring is seen. |
| 5 `ropes_at_most`, `every_rope_counts`, `rope_memory`, `same_place` | Right. |
| 6 `tied_rope` | Right after repair. The ropes of the theorem have different lengths. |
| 7 bits for each length | Right. In fact 18³ choices are enough where 26³ are counted. |
| "A rope adds no puzzle", "it saves parts" | Overstated before. The first holds up to the slack, the second for hidden parts with a bounded number of places. |

Checked in the sources: Lemma 6.16, Corollary 6.22 and Question 6.28 of Ozawa, Theorem 1 of Boissonnat and others, and the abstract on physical unknots. Not checked: Proposition 4.2 of that last paper.

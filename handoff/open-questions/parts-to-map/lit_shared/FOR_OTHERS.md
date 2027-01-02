# Tricks, bounds, pitfalls and test puzzles from the literature

Third version, updated as reading goes on. Status of each claim is given. "derived" = short argument written here, not from a paper.

## 1. Closest earlier results (cite these, do not claim the idea)

- **THE SLIDE METHOD IS KNOWN: Schweikard and Schwarzer, Detecting geometric infeasibility, Artificial Intelligence 105 (1998) 139-159,
  https://www.sciencedirect.com/science/article/pii/S0004370298000769** (body read through a fetched OCR text). Many polyhedral parts, translations only, all moving
  at once. Each PAIR of parts has a "floorgraph": convex regions outside the pair's obstacle, joined by shared doors. A "D-node" = one region for every pair
  (our label), feasible if its linear program is. Search from the start's D-node, replacing ONE pair's region at a time by a neighbour, one LP per step.
  Lemma 1: straight segments inside are free. Lemma 2: neighbours differ in one pair. Lemma 3: every free path is followed, so an empty list proves "infeasible".
  At most O((k^2 m)^D) expansions. Planar tests: 17 nested parts, 18,600 D-nodes for one proof. Merging redundant cells on the fly ("D-node reduction"):
  Schwarzer and Schweikard, ICRA 2001, 1537-1542. Thesis: Schwarzer, TU Muenchen 2000, https://d-nb.info/962069280/34 (chapters 1 and 2 read).
  So: say "we use the cell search of Schweikard and Schwarzer". NOT in it: gap as a parameter, a stored checkable certificate, box closure by shortest paths, turns,
  the whole map with dead ends, machine-checked proof. They note the fewest-moves path is not solved.

- **Boxes, pairwise order cells.** Kanj and Parsa, SoCG 2024, https://arxiv.org/abs/2402.17846. For k axis-parallel rectangles of any sizes
  in a box, each pair has 5 relative orders per axis, 25 in all. A "configuration" lists them for every pair. Prop. 3: any two placements
  with the same list are joined inside the box by at most 2k single-robot straight axis moves. Prop. 4: so a shortest plan has at most
  2k * 5^(k(k-1)) moves. That is the room idea for plain rectangles in the plane. They use it only to bound the plan length, then guess plans and
  solve linear programs. They do not walk the graph of orders and do not treat non-convex parts, 3D, gaps or turns.
- **Varava, Carvalho, Kragic, Pokorny**, https://arxiv.org/abs/2002.02715 (turning, disconnection proof). Shrink the moving object to its
  e-core (points at least e inside). A turn by angle t moves a point at most 2 sin(t/2) * radius. For all turns within a ball
  around s with 2 sin(t/2)*rad < e, the real object contains the e-core at orientation s. So 3D free space at s (translations only)
  is an OUTER map for the whole rotation ball. Glue neighbouring balls where components overlap. Prop. 2: not joined there => not joined really.
  Only the "no" direction, one moving object, unions of balls, 576 to 36864 rotation slices.

## 2. Error bounds for turns

- Exact chord: angle t moves v by at most 2 sin(t/2)|v_perp| (v_perp = distance from the axis).
- Rodrigues with tilt vector w, |w| = t: R(w)v = v + w x v + e, |e| <= (1-cos t)|v_perp| + (t - sin t)|v_perp|, and the two parts are
  orthogonal, so |e| <= sqrt((1-cos t)^2 + (t-sin t)^2)|v_perp| <= t^2/2 |v_perp| for every t (derived: e^{it}-1-it has modulus <= t^2/2).
  So "about |w|^2|v|/2" is a true upper bound for the exponential chart, for all t, no extra third-order term needed.
- Two moving parts: errors add, one term per part (each with its own w and lever arm).

## 3. Pitfalls

- **Eroding pieces is not eroding the part.** If an L is two boxes that share a face, shrinking each box by e opens a slit of width 2e inside the
  part. Use ALL maximal boxes (overlapping). Then the union of the shrunk maximal boxes equals the part shrunk by e in every
  axis direction (derived: a small cube inside the part is a box inside the part, so it lies in a maximal box). Exact for boxes only.
  For general polyhedra there can be infinitely many maximal convex pieces. Then shrink only real outer faces and keep inner cut faces.
- **Shared faces make no slit at gap 0** (derived): if the open union of one part meets the open other part, the overlap is open and
  nonempty, so it meets the open interior of some piece pair. Testing piece pairs is exact when all pieces are full-dimensional.
- **Contact-only passages.** Closed rooms may share just one point or an edge. That is a legal motion in the touching model and vanishes at every
  positive gap. Report the dimension of each shared set (or the critical gap, which is then 0) beside each link.
- **Two cells of one pair that overlap versus touch.** For boxes, cells "left of" and "above" overlap in a quadrant. Use closed half-spaces
  clipped by nothing (few big overlapping cells) instead of a partition: fewer rooms and the same union.
- Same room under different labels is common with overlapping cells. Hash the closed DBM (canonical form) to merge them, but
  keep every label's flips (neighbours depend on the label) or flip against the merged set of active cells.

## 4. Difference constraints (DBM)

- Closure O(n^3). Adding ONE constraint to a closed system: O(n^2): d[i][j] = min(d[i][j], d[i][a]+c+d[b][j]). Empty iff a diagonal goes < 0,
  i.e. d[b][a] + c < 0. So a single flip is: recompute without the old pair constraint (may need full closure) then one O(n^2) insertion.
- With integer bounds the closed matrix is integer and every vertex of the room is integer. No rounding anywhere.

- **Critical gaps are cycle ratios.** With faces pulled in by e every pair inequality is x_j - x_i <= c + 2e. A system fails exactly when a cycle has
  sum(c) + 2 m e < 0, m <= number of parts on the cycle. So a room's least gap is max over cycles of -sum(c)/(2m): a fraction with denominator at most 2*(parts).
  Exact test at a given e = p/q: multiply everything by q, stay in integers. Bisection plus "round to the only fraction with small denominator" is exact.
  Check against Plachta 2021 (https://msp.org/agt/2021/21-3/agt-v21-n3-p08-s.pdf): equal squares in an a x b rectangle change only at sides a/j, b/j.
- **Contact normals turn too.** For a corner v of part j against a face (unit normal n, in part i), with base rotations absorbed, tilts a (part i) and b (part j),
  y0 = corner seen from i at the base pose, d = change of the relative shift: n.R_i^T... is replaced by n.(y0 + d + b x v) + (a x n).y0, and the error is at most
  |b|^2|v|/2 + |a|(|d| + |b||v|) + |a|^2(|y0| + |d| + |b||v|)/2.  Note the term |a||d|: it is only second order if the room is small in shift.
  Long slides need several charts along the slide, or the shift measured in part i's own frame. (derived, and 200,000 random cases never exceeded it, `tilt_check.py`.)
- **Exact contact never ends.** Zhang-Kim-Manocha and star-shaped roadmaps may run forever at gap 0. Ask turning questions at a positive gap.
  A planner at resolution e can promise only: finds paths with clearance > K e, says "no" if none with clearance > e/K exists (Yap). Report "unknown" between.

## 5. Test puzzles with known answers (ready to run)

- **Nine converted cubes (not in this repository, because the source has no license), in the shared parts format.** They have 3 to 6 parts with PUBLISHED levels (Chen, Wang, Song, Bickel, Computational design of
  high-level interlocking puzzles, SIGGRAPH 2022, code and 52 puzzle files at https://github.com/Linsanity81/High-LevelPuzzle). `expect.grid_level` is the fewest
  slides until some group is free (a slide = one group, one axis, any distance). Recomputed here with an independent search
  (`lit_shared/level.cpp`): 49 of 52 files read and every level agrees with the published one, 3 files are not in the plain format.
  Cells are 10000 um and every outer face is pulled in by 150 um. Boxes are ALL maximal boxes, so the shrink is exact.
  Small ones first: k4_4cube_level5 (33 boxes), k3_4cube_level8 (24), k3_6cube_level3, owl_level7, k3_5cube_level11, k6_5cube_level13, k4_5cube_level16, k5_6cube_level27 (105).
  By `grid_motion` (Lean) the continuous slide answer must be "solvable", and nothing comes off in fewer grid moves. Few grid states (17 to 70), so the map should be small.
  Convert more: `python3 -I puz2json.py FILE.puz ORDER OUT.json SHRINK LEVEL` (ORDER is printed by `level`).
  The repository shows an MIT badge but ships no license file, so do not commit these files. Commit the converter and the link.
- **Three at once** (ready: `examples/three_at_once*.json`, maker `three_at_once.py`). Flat ring of three parts with slanted pegs, one held still with the plates. Loose A and B must move
  at once, A along (2,1) and B along (1,2). Glue B to C, or widen one peg: impossible. slides.py gives all three right answers in under a second.
  PITFALL found on the way: with goal "out" and NO part of the ring held still, the whole ring slides off the plates as a group and then falls apart upwards. A program that says "possible" is right.
- slides.py on the level puzzles above (60 s limit): 7 of 9 solved with a correct check (23 to 133 rooms). k5_6cube_level27 and k6_5cube_level13 ran out of time.
- For parts made of whole cubes coordinated motion at different speeds is never needed (GridMotion.lean), so test it with slanted faces.
- **Coordinate motion, translations only** (Bell, Bridges 2024, https://archive.bridgesmathart.org/2024/bridges2024-187.pdf): three rods-and-holes pieces
  of a hexagon come apart only with three velocity vectors forming an equilateral triangle (one-dimensional, D=1). A square in four pieces has D=2.
  Coffin's Rosebud: 6 pieces, D=1, needs all at once.

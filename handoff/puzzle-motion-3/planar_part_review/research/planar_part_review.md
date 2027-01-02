# Second reading of one sliding plate

**Verdict: RIGHT AFTER REPAIRS.** The main theorem of [planar_part](planar_part.md) holds as stated, and so do the version with straight bars, the version with solids and the exact border. No construction had to be changed. Six passages said too much or too little, and their corrected text is in section 4. One real gap was in the meaning of the main theorem. It speaks of a rule between a plate and a slider on a Y, and solids were given only for the plate with three bars. Section 5 closes this gap with two true solids, a plate and a tilting stool.

## 1. The theorem in my own words

**Definitions.** A *plate* is a part that slides in a plane and never turns, so its position is a point $X$ of a rectangle. A *slider* is a part with one coordinate, a point $H$ of a finite graph called its track. The track may prescribe how the slider turns. A *rule* between two parts is a closed set of allowed pairs of positions. The *position space* is the set of all allowed positions of the whole machine, whether or not they can be reached from a start. Two spaces have the same *shape* when they are homotopy equivalent.

**Main theorem.** Let $K$ be a nonempty finite complex of dimension at most two. Then there are a plate, a slider on a track with three arms, and one rule between them, three coordinates in all, such that the space of all allowed positions has the shape of $K$. Among machines made of plates, sliders and single parts whose free positions form a manifold of dimension three, with rules on single parts and pairs, a kind that serves every $K$ has at least three coordinates, and with exactly three it is a plate beside a slider on a track with a branch. So every finitely presented group is the group of closed motions of such a pair, and for one fixed pair no algorithm tells which closed motions can be shrunk.

**What one rule means here.** With only two parts, a rule between them is any closed set in the product of a rectangle and a Y. So the first half of the theorem says exactly this. *Every nonempty finite complex of dimension at most two is homotopy equivalent to a polyhedron inside the product of a rectangle and a Y.* The machine is a way to read this sentence. That real parts can carry out the rule is a separate statement, see section 5.

**The other statements of the note.**

* *Straight bars.* A plate and two sliders on straight tracks do the same, with one rule for each of the three pairs. So do a plate and three straight bars, and then every $X$ leaves each bar an interval of stations.
* *Border.* Let there be one plate and otherwise only parts on tracks. All complexes of dimension two occur exactly when some track has a branch or at least two parts sit on tracks. With one part on a track without a branch, first homology has no torsion, and the loop question has an algorithm when the rule is given by compact rational polyhedra.
* *Solids.* The plate with three straight bars can be made from four connected solids that only slide, with seven places of contact and a fixed clearance on the grid complex.
* *Board.* On a five by five board with three rooms there are 113 positions, and their space is a projective plane.

## 2. What I checked

| Step | Result | Reason |
|---|---|---|
| The space $P$ is the hall with one disc for each outline | Right | $\partial D\times$arm with $D\times$end on top is a disc. Discs of one family are disjoint, and different arms meet only in the center. |
| $P$ is the set of filled cells of the grid | Right | A product cell is legal exactly when its board side lies in the right set, and for discs and outlines this can be read from corners. |
| Shape of the hall | Right | The open squares around the rooms are disjoint, so the hall is connected with a free group on the rooms. |
| Plans from words: sizes, lanes, distances | Right, repair R1 | The number $N$ of columns was not fixed. Feet of neighboring teeth are exactly two apart in the worst case. |
| Pairs of rooms, $\rho_k\rho_{k+1}=1$ | Right | Seen from the corridor above, an outline passes the left room first. The last room lies on one disc only, so the rooms cancel one by one. |
| Comparing lanes | Right | In the rows above, the rectangle between two lanes holds the rooms $0,\dots,2k-1$, and these are whole pairs of family one. |
| The outline of a comb is the word | Right | Run counterclockwise it passes its teeth from left to right. |
| Empty words, unreduced words, no generator, no relator | Right | They give a sphere at a point, the word itself, a board without rooms and a hall without pages. |
| Several components | Right, repair R1 | For solids the boards must lie in one rectangle. |
| Fiber lemma | Right | The gluing lemma applies cell by cell, and the quotient is the hall with the three families glued along outlines. |
| The tables for two and three bars | Right | I recomputed 12 and 20 settings and all 35 cases from the tables with my own program. |
| Limits: no torsion, residual finiteness, no second homology in the plane | Right, repair R2 | The identity of $Y$ factors through a compact manifold of dimension at most three. The class of parts has to be named. |
| Parts on tracks only | Right | This is the [guide limit](guide_limit.md), which allows branched tracks and rules on single parts and pairs. I used it as stated and did not read its proof again. |
| The border and the least number of coordinates | Right, repair R2 | The list of cases is complete for the named class of parts. |
| Undecidable and decidable loop questions | Right, repair R5 | The plan is computed from the presentation. Residual finiteness alone gives the algorithm on the other side. |
| Pin against column, peg against peg | Right | Recomputed in slanted coordinates. All seven places give open boxes of half width $\alpha$. |
| Retraction onto the grid complex | Right | The boxes contain the closed half boxes and stay inside the open unit boxes, which is what the [grid theorem](crossbar_retract.md#theorem-with-general-collision-shapes) needs. |
| Joining the solids | Right, repair R3 | The text was too short to check. The details are in R3. |
| Order of the sizes | Right | First $\alpha$, then the height $T$ of the pins, then the factor that spreads the places apart. No choice depends on a later one. |
| Closed and open boundaries | Right | $P$ is closed. If solids may touch, the blocked boxes are open, and if they may not, the boxes are closed. The grid theorem covers both. |
| Tolerance under a quarter step | Right only for two faces together, repair R4 | The size of a box is the sum of the sizes of pin and column. |
| Two straight bars are not connected solids under these rules | Right | The blocked set of plate and bar $s$ is cut in two by a free sphere, and two connected solids that only slide block a connected set of displacements. |
| The three rooms | Right, repair R6 | See section 3. |

I also ran the program of the note. Its ten tests pass, and its table agrees with the note.

Parts of the plan that touch at corners do no harm. The open squares around two rooms may share a side or a corner, and that side or corner belongs to the hall. Discs of one family keep two steps apart, so no unit cell has corners in two of them.

## 3. The board with three rooms, rebuilt

I wrote a new [program](../../lab/planar_part_review.py) from the drawing of the board and the rule alone. It finds the positions by playing from one corner.

* There are 113 positions, 224 steps and 112 legal squares, and no legal position is missed by playing.
* Every step is a side of exactly two squares, and the squares around each position form one ring. With $113-224+112=1$ the space is a projective plane.
* Homology over the integers is $\mathbb Z$, $\mathbb Z/2$ and $0$. Over the field with two elements the ranks are 1, 1, 1, and over the field with three elements 1, 0, 0.
* The double cover has 226 positions. It is again a closed surface, in one piece, with Euler number two and no first homology, so it is a sphere. One lap around A, B or C is a path between the two positions above one point, so **one lap can never be shrunk**.
* **Two laps shrink in exactly 112 changes, and each of the 112 legal squares is used exactly once.** The program finds the list and replays it on the board. This is no accident. A lap cuts the projective plane open into one disc whose rim is the lap run twice.

**How small can it be?** No plan with fewer than 25 points gives a projective plane. The number of positions is not the least. Cut the corner $(4,4)$ from page BC, so that its outline turns at $(3,4)$, $(3,3)$ and $(4,3)$. Then there are 112 positions, 222 steps and 111 squares. The space still has the shape of a projective plane, but one square at home now sticks out with two free sides.

*Proof that 25 is least.* The class of an outline in the first homology of the hall is the sum of the rooms inside. So first homology is described by a matrix with entries 0 and 1, one row for each page and one column for each room. With at most two rooms all its minors are $0$ or $\pm1$, and there is no torsion. So there are at least three rooms. Rooms lie off the rim and differ by at least two in one coordinate. On a board with three or four rows the rooms lie in at most two neighboring rows, so their columns differ by at least two and there are at least seven columns. With four rows that makes 28 points, and with at least five rows and five columns there are at least 25. So a board with fewer than 25 points and three rooms has three rows, or three columns, which is the same picture turned. All rooms then lie in the middle row. There a page that contains one unit square next to a room contains all four, because its outline avoids them. So a page holds consecutive rooms. A matrix whose rows are intervals of ones has all minors $0$ or $\pm1$, so again there is no torsion. $\square$

## 4. Repairs, ready to paste

**R1, the plan.** In *Rooms* replace the second sentence by the following.

> It contains rooms $r_{i,0},r_{i,1},\dots,r_{i,N-1}$ at horizontal distance four, with the same columns in all rows. If there are no words take $N=1$. Otherwise let $N=2M+2$, where $M$ is the number of letters in all words, with every empty word counted as one letter.

In the definition of a plan add the following.

> Distances between discs are measured by the larger of the two coordinate differences.

Replace *Several components* by the following.

> **Several components.** Put one plan for each component into one large rectangle, with at least one row or column of grid points between any two of them, and use the same three arms. Grid points outside the plans are never allowed. The position space is the disjoint union of theirs. So every nonempty finite complex of dimension at most two occurs, connected or not. In the solid versions below, a column of full height blocks such a grid point at every station.

**R2, what is least.** That a single part with three coordinates fails is proved only when the free positions of that part form a manifold, and it is false in general. A part whose guide is shaped like a plane times a Y has three coordinates as well, and by Theorem 1 it reaches everything. Replace part 3 of Theorem 3 by the following.

> 3. Suppose that the free positions of all parts together, before any contact is imposed, form a manifold of dimension at most three. Examples are one solid that slides in space, one plate that slides and turns, and a plate beside a part on a track without a branch. Then the group of $Y$ is residually finite, whatever the rules are. So $Y$ is not the complex of $\langle a,t\mid ta^2t^{-1}=a^3\rangle$.

Replace the paragraph after the corollary by the following.

> **The least number of coordinates.** Consider machines whose parts are plates in a plane with two coordinates, sliders on tracks with one coordinate, and parts whose free positions form a manifold of dimension three. Rules concern single parts and pairs. If such machines of one type reach every finite complex of dimension two, they have at least three coordinates in all. If they have exactly three, they consist of one plate and one slider on a track with a branch. With tracks that have no branch the least number is four, one plate and two bars. Indeed, sliders alone fail by part 1, a plate with at most one track without a branch fails by part 2, and one part with a manifold of positions fails by part 3.

**R3, joining the solids of Theorem 4.** Replace *Joining* by the following.

> *Joining.* At each place of contact the two solids lie on opposite sides. For a plate and a bar these sides are below and above, for two bars they are the two ends of the second axis. Let one rod leave the place on each side, straight away from the other solid. Choose seven points in space and for each of the four solids a polygonal tree that ends at the points of its places, with the directions just described. Different trees meet in these points only. Magnify points and trees by a factor $\lambda$, put the places of contact at the magnified points without magnifying them, and replace the trees by rods of thickness one. All parts of the solids move by less than a fixed amount, which does not depend on $\lambda$. At distance $r$ from a place different trees are farther apart than a multiple of $r$, as long as $r$ is at most a multiple of $\lambda$, and near the place the two rods are on opposite sides. So for large $\lambda$ nothing meets except the pieces of one place. The rails and their end stops are ideal and are not built.

In the last paragraph of the proof, the distance between the solids follows from the slanted coordinates. Each of them changes by at most $\sqrt2$ times the distance moved, so at every pose of $Q$ the solids are at least $(1-\alpha)/\sqrt2$ steps apart.

**R4, tolerance.** As written, each face could be taken to be off by nearly a quarter step. That is too much, because the error of a box is the sum of the errors of two solids. Replace *Tolerance* by the following.

> **Tolerance.** With $\alpha=\tfrac34$ the conclusion stays true when the two faces that meet at a contact are together off by less than a quarter step, for instance each of them by less than an eighth. They may also be tilted or rounded. It is enough that every pin, column and peg is a convex solid which contains the ideal one for some $\alpha_1>\tfrac12$ and lies inside the ideal one for some $\alpha_2<1$. Then each pair blocks a convex set of poses between the two ideal boxes, and the grid theorem applies to it. Errors have to be fixed. Play in the guides is not covered.

*Proof.* Two convex solids that only slide block a convex set of displacements, and this set grows with the solids. So for a column and a pin it lies between the ideal sets for $\alpha_1$ and $\alpha_2$. Cut it at each station $k$ below the bound to the part with $k-1<b<k+1$. Each piece is convex, contains the closed box of half width $\tfrac12$ and lies in the open box of half width one. Together the pieces are the whole set within the travel. These are the three conditions of the grid theorem. For two pegs no cut is needed. $\square$

**R5, the decidable side.** Replace the first sentences of this paragraph by the following.

> **On the other side of the border the question is decidable.** Let one plate and one part on an interval or a ring have a rule given by finitely many compact rational polyhedra. A regular neighborhood of the legal poses is a compact manifold of dimension three with the same groups. These groups are residually finite. So two searches that run side by side always come to an end, one for a proof that the given word is trivial and one for a map to a finite group in which it is not.

**R6, the three rooms.** After the second rule for closed plays add the following.

> A unit square is made of two horizontal and two vertical steps of $X$, or of two equal steps of $X$ and two equal steps of the page slider.

Without the second kind no lap could be carried onto a page. Replace the last sentence of that section by "The space is connected and $113-224+112=1$. So the position space of this puzzle is a projective plane with nothing attached." Replace "The three-room board is the smallest way to use the third arm" by the following.

> No plan with fewer than 25 points gives a projective plane, see the [second reading](planar_part_review.md#3-the-board-with-three-rooms-rebuilt).

## 5. Two true solids with three coordinates

The note makes the plate with three bars from solids. For its main theorem, the plate with one slider on a Y, it gives only the rule. The gap is real. A point inside a page is allowed at home and on the turned page, but not in between. A pin over a stepped relief leaves one interval of heights at each point, so it cannot carry this rule alone. The cure is a slider that tilts.

**Theorem 5.** For every plan there are two connected polyhedral solids with the following properties. The plate slides in a rectangle and never turns. The other solid is a stool with three feet. It follows a track with three arms of four steps, which prescribes its lift and its tilt. The space of all poses in which the two do not overlap is homotopy equivalent to $P$. So every nonempty finite complex of dimension at most two is, up to homotopy, the whole position space of two connected solids on ideal guides with three coordinates in all.

**The track.** Write $(s,t,u)$ for the heights of the three feet in steps. Home is $(0,0,0)$, and the arms are

* arm 1: $(1,0,0),\ (2,0,0),\ (2,1,0),\ (1,1,0)$,
* arm 2: $(-1,0,0),\ (-2,0,0),\ (-2,1,0),\ (-1,1,0)$,
* arm 3: $(0,0,1),\ (0,0,2),\ (0,1,2),\ (0,1,1)$.

Each step moves one foot by one. At a grid point $X$ the plate allows each foot one interval of heights.

| foot | lowest height | highest height |
|---|---|---|
| first, $s$ | $-2$ on $\partial\Omega_2$, $-1$ inside $\Omega_2$, otherwise $0$ | $2$ on $\partial\Omega_1$, $1$ inside $\Omega_1$, otherwise $0$ |
| second, $t$ | $0$ in the hall, $1$ on a room | $1$ |
| third, $u$ | $0$ | $2$ on $\partial\Omega_3$, $1$ inside $\Omega_3$, otherwise $0$ |

So $X$ must lie in $F$ at home, and in $F\cap\Omega_a$, $\partial\Omega_a$, $\partial\Omega_a$, $\Omega_a$ at the four stations of arm $a$. Over a cell $\sigma$ of the board the legal part of the track has these pieces. Around home there is a star if $\sigma\subset F$. The end of arm $a$ is legal if $\sigma\subset\Omega_a$. The whole arm is legal exactly when $\sigma\subset\partial\Omega_a$, and otherwise its third station separates its end from home. These are the conditions of the fiber lemma, whose proof works for a track as well as for bars. So the filled cells of board times track form a complex $Q'$ with the shape of $P$.

**A grid theorem for tracks.** The [grid theorem](crossbar_retract.md#theorem-with-general-collision-shapes) remains true with two changes. One axis may be a finite graph with edges of length one and no edge from a vertex to itself. Its pivots are inner points of the edges, and the interval $(q-1,q+1)$ becomes the set of points less than one step from the vertex $q$. Condition 3 may be replaced by this weaker one.

> 3\*. Let $z\in F_f$ lie in a closed unit cell $Z$, and let each coordinate of $p\in Z$ be the pivot of $Z$ or the specified station. Then the segment from $p$ to $z$ lies in $F_f$.

*Proof.* The expansion moves each coordinate inside one closed edge and fixes stations, so its formulas agree where edges meet. A specified station is an end of the smallest cell exactly when the point is less than one step away. Convexity was used once, for the segment from $p$ to $z(v)$, where each coordinate of $p$ is a pivot or a station that is already reached and equals the specified one. This is 3\*. All other steps of the proof are unchanged. $\square$

**The two solids.** Fix $\tfrac12<\alpha<1$ and a triangle with corners $P_1,P_2,P_3$ in the horizontal plane through the origin. Let $R$ be large. For $c=(s,t,u)$ there is exactly one function $q+\kappa\cdot p$ on this plane with the values $s,t,u$ at $RP_1,RP_2,RP_3$. Here $q$ is bounded, $|\kappa|$ is at most a constant over $R$, and both are linear in $c$. The stool is turned about a horizontal axis through the origin by the rotation with vector $\omega=(\kappa_2,-\kappa_1,0)$ and then lifted by $q$. Since $\omega\times p=(\kappa\cdot p)\,e_3$ for horizontal $p$, a point of the stool near $RP_b$ moves by $c_b\,e_3$ plus an error. On a region of fixed size around $RP_b$ this error and its slope along the track are at most $C/R$.

Let $T$ be larger than the travel of the plate and than ten steps. At foot $b$ the stool has an upright pin with a square base of side $\alpha$ and height $T$. For a lower bound the plate carries, for every grid point $(i,j)$ whose lowest height $\mathrm{lo}$ is above the least station of this foot, a column with base
$$|\xi+i|\le\tfrac\alpha2,\quad|\eta+j|\le\tfrac\alpha2$$
around the axis of the foot. It stands on a slab far below and ends at height $\mathrm{lo}-1+\alpha$, measured from the lower end of the pin at home. For an upper bound the same picture hangs above the upper end of the pin, and the argument below is the same upside down. The first foot uses both ends of its pin, the second the lower end, the third the upper end.

**What a column blocks.** Let $\Gamma$ be a column, $\Pi$ a pin, and $h$ support functions. At the plate position $(x,y)$ and the track point $\tau$ with heights $c$ and stool pose $g_c$, their interiors meet exactly when for every unit vector $n$
$$f_n(x,y,\tau)=h_\Gamma(n)+n\cdot(x,y,0)+h_{g_c\Pi}(-n)>0 .$$
Without the error this is $f_n^\infty=h_\Gamma(n)+h_\Pi(-n)+n_1x+n_2y-n_3c_b$, which is affine on every product of a unit square of the board and an edge of the track. Then column and pin meet exactly when $|x-i|<\alpha$, $|y-j|<\alpha$ and $c_b<\mathrm{lo}-1+\alpha$. In general $f_n=f_n^\infty+e_n$, where $e_n$ and its slope are at most $\varepsilon=C'/R$ for all $n$ at once, because a maximum of functions with small values and slopes has small values and slopes.

For every station $w$ of the track with $w_b<\mathrm{lo}(i,j)$ let $F_f$ be the part of the blocked set of this column with $\tau$ less than one step from $w$. Put $m=\alpha-\tfrac12$ and take $R$ so large that $5\varepsilon<m$ and $\varepsilon<1-\alpha$. I check the conditions of the grid theorem with midpoints as pivots.

* *The patterns cover everything.* On an edge the height $c_b$ runs between its values at the two ends. So if $c_b(\tau)<\mathrm{lo}$, then an end less than one step from $\tau$ has height below $\mathrm{lo}$.
* *Inner coverage.* If $|x-i|\le\tfrac12$, $|y-j|\le\tfrac12$ and $\tau$ is at most half a step from $w$, then $c_b\le\mathrm{lo}-\tfrac12$. The displacement lies at depth at least $m$ in the box it must avoid, so $f_n^\infty\ge m$ and $f_n\ge m-\varepsilon>0$ for all $n$.
* *Outer exclusion.* If $|x-i|\ge\alpha+\varepsilon$, then $f_n\le0$ for one of the two vectors $n$ along the first axis. The same holds for $y$ and for the height. Since $\alpha+\varepsilon<1$, the blocked set stays less than one step from $(i,j,w)$.
* *Condition 3\*.* Let $z\in F_f$ and $p$ be as in 3\*, so $f_n(p)\ge m-\varepsilon$ for all $n$. Suppose $f_n\le0$ for some $n$ at some inner point of the segment from $p$ to $z$. Parametrize the segment by $r\in[0,1]$ and write $f_n=A+e$ with $A$ affine, $|e|\le\varepsilon$ and slope of $e$ at most $2\varepsilon$. At $r=0$ we have $A\ge m-2\varepsilon$, and at the inner point $A\le\varepsilon$. So $A$ falls with slope at least $m-3\varepsilon$, and $f_n$ falls with slope at least $m-5\varepsilon>0$. Then $f_n(z)<0$, against $z\in F_f$.

So the space of poses without overlap at the feet has a strong deformation retraction onto $Q'$. On $Q'$ every pin keeps a distance of at least $1-\alpha-\varepsilon$ steps from every column, since some coordinate is a full step away from each forbidden place.

**Nothing else meets.** At each foot the slabs of the plate lie far below and far above, and a rod leaves each of them straight down or straight up. The pin has one horizontal rod, which leaves from its middle. Choose two polygonal trees in space that meet only in $P_1,P_2,P_3$ and end there. The tree of the plate comes from below and from above at $P_1$, from below at $P_2$ and from above at $P_3$. The tree of the stool comes from the side. Magnify them by $R$ and give them thickness one. Every point of either solid moves by less than a constant that does not depend on $R$, because the stool has size at most a constant times $R$ and turns by an angle of at most a constant over $R$. At distance $r$ from a foot the two trees are farther apart than a multiple of $r$. So outside a ball of fixed size around each foot they never meet, and inside the ball only pins and columns can meet. $\square$

The proof uses only that each foot moves almost straight up and down. So a fixed small error in the shape of the guide does no harm. Play in the guides is not covered.

**Check.** The [program](../../lab/planar_part_review.py) builds both solids for the three rooms with $\alpha=\tfrac34$ and a lever of a million steps. Rotations are exact fractions. Of 1,500 poses, legal, nearly legal and random, 137 lie closer than a ten thousandth of a step to a face of an ideal box and are left out. At the other 1,363 the true solids overlap exactly when the pose lies in an ideal box.

## 6. Earlier work

**One loose part.** [One body](one_body.md) and its [second reading](one_body_review.md) show that one rigid body in one room, free to slide and turn with six coordinates, already carries every nonempty finite complex of dimension at most two. It needs no guides, it is made of true solids, and its captive region shrinks onto an embedded copy of the complex. The list of contacts is in Lean (`free_iff` in [OneBody](../../proofs/OneBody.lean)). So neither the groups nor the undecidable loop question are new for a machine with few parts. The note may claim three things beyond it.

* Three coordinates instead of six, with a proof that three is the least number.
* One rule between two parts. The list of contacts of one body grows with the number of rooms and the square of the number of pages.
* Whole steps on a board, so that the position space is a finite cube complex that can be listed.

The price is a pair of ideal guides. Neither theorem contains the other.

**Sellen.** The papers of [1993](https://doi.org/10.1007/3-540-57322-4_3) and [1997](https://doi.org/10.1023/A:1018963923924) say in their abstracts that every finitely presented group is the fundamental group of the configuration space of a plane scene of independently moving rigid objects. I could not get the full texts. The abstracts name no number of objects or coordinates and speak of groups, not of homotopy types. So as far as they show, neither the count of coordinates nor the theorem on complexes is contained there. Whether his scenes use few objects remains to be read.

**Linkages.** [Hopcroft, Joseph and Whitesides](https://doi.org/10.1137/0213038) (1984) show that it is PSPACE-hard to decide whether a joint of a planar linkage can reach a given point. This is a question about reaching a pose, not about the shape of the position space. [Kapovich and Millson](https://arxiv.org/abs/math/9803150) show that linkages in the plane realize real algebraic sets and smooth manifolds, up to several copies. Their number of joints grows with the equations. So neither work contains a count of parts or coordinates.

**Embeddings.** Two theorems of topology stand close to the first half of the main theorem, and the note should name both.

* Every finite complex of dimension $n$ is homotopy equivalent to a polyhedron in $\mathbb R^{2n}$ (Stallings, with a short proof by [Dranišnikov and Repovš](https://doi.org/10.1017/S0004972700012338)). So two plates with one rule between them, four coordinates in all, reach every complex of dimension two at once. What needs work is three coordinates, or four with rules on pairs of straight bars.
* Every compact polyhedron of dimension $n$ embeds in a product of $n$ trees and an interval ([Melikhov and Zając](https://arxiv.org/abs/1102.0696), Theorem 1.2). So three sliders, two of them on branched tracks, carry every complex of dimension two exactly, if one rule may concern all three parts at once. With rules on pairs they cannot, by the guide limit. This shows that the restriction to pairs in the count of coordinates is needed.

I found no source for the product of a rectangle and a Y. That is the outcome of a short search.

## 7. What stays unproved

* All guides, rails and end stops are ideal. Play in the guides, forces, and the way to put the solids together are not treated.
* Only the homotopy type of the position space is controlled, not travel or the number of moves.
* Whether a plate and two straight bars that never turn can be connected solids is open. So is the question whether the slider on a Y can do without tilting.
* Section 5 is new and has had no second reading of its own.
* The full texts of Sellen were not available.

## Reproduce

Run **python -B lab/planar_part_review.py** for the board, the cases of the fiber lemma and some plans, and **python -B lab/test_planar_part_review.py** for all [checks](../../lab/test_planar_part_review.py). They use the standard library only and share no code with the program of the note.

* The board is read from its drawing. Homology is computed over the integers, and the double cover and the recipe for two laps are found from the list of legal squares.
* The fiber lemma is checked in all 35 cases for the Y, two bars, three bars and the stool.
* Plans are built from the words of the proof of Theorem 1, with the repair of $N$. For thirteen chosen and six random presentations the plan conditions hold point by point and the Betti numbers over the fields with 2, 3 and 5 elements agree with the presentation. For small ones the number of maps of the group to the permutations of three letters agrees as well.
* The plate and the stool are tested as true solids in exact fractions.

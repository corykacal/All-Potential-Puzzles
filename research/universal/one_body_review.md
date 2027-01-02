> A second written check of the proof, not in Lean. The note now contains the three repairs and the reference from section 2. The [index](../../index/theorems.md) gives the current status.

# Referee report on [one_body](one_body.md)

**Verdict: RIGHT, after three small repairs of wording.** I worked through every step and tried to break it. No step is wrong, and I found no counterexample. The theorem stands as stated: one loose rigid part in one room is enough for every finite complex of dimension at most two.

The three repairs are short and complete in section 4.

1. The sizes of a window are chosen in an order that does not quite work as written. Explicit sizes that work for every plan are given below.
2. The cover lemma needs the page points to be corners of the chosen line arrangement.
3. In the version for several components, page 0 must be one of the pages with an empty list.

One sentence on earlier work is also missing. See section 2.

## 1. The theorem in my words

Take any finite drawing made of points, edges and triangles, in a space of any dimension. There is one solid, connected part and one solid, connected room with this property. Look at every pose in a closed box of poses where the two solids do not touch. No motion leaves the box. The set of these poses can be shrunk, inside itself and with the target held still, onto a copy of the drawing.

The proof has three layers, and I read them separately.

* **A list of rules.** Finitely many distant contacts read one pose at different places. Each forbids an open convex set of readings that is open toward one side.
* **The space the rules leave.** It is a floor plan with one page per disc. Its shape is read off by collapsing walls.
* **Real solids.** Opposed rods carry out the rules, with one small trim for all of them and a rotation that is not idealized.

I attacked the first layer with my own list of contacts and my own program, in exact integers. The list is in section 5. On 644,342 poses in eight sizes, with at most three rooms and at most three pages, the free poses are exactly the ones in the intended space. The poses include points at distance 1/256 of a step or less from every wall, and heights at the edge of every window. Each missing point of a wall was removed by exactly one contact, the window of that wall. I did not run the checker that comes with the note, and I did not look at its table of rod counts.

## 2. Earlier work

* Jürgen Sellen, *On the topological structure of configuration spaces*, Lecture Notes in Computer Science 737 (1993) 50–64, [doi 10.1007/3-540-57322-4_3](https://doi.org/10.1007/3-540-57322-4_3), and Annals of Mathematics and Artificial Intelligence 19 (1997) 335–354, [doi 10.1023/A:1018963923924](https://doi.org/10.1023/A:1018963923924). The abstract says that for every finitely presented group there is a plane scene of rigid, independently movable objects whose configuration space has that fundamental group. This is the closest earlier theorem I found, and the note should cite it. I could read only the abstracts. They do not say how many objects move.
* I found no source for one rigid body, and none for all complexes of dimension two in place of their groups. That is the result of a search, not a claim of priority.

## 3. Step table

| Step | Status | Reason |
|---|---|---|
| Lever readings and the coordinates (X, Y, d, ω_z) | Right | Recomputed from q + ω × s. The six coordinates are an invertible linear change. |
| Cover lemma | Right, repair R2 | For p in the cell C and z in the covering set, every point strictly between them has the signs of z, so it lies in the cell of z. The set V is open and contains p, so it meets that cell, and being a union of cells it contains it. |
| Floor plan | Right | The top of the hall is continuous, step i of a room has slope −2i, rooms are separated by gaps of width one, and each Ω_j is a disc. |
| The identity ν_j · b_k = 1 + j² − (k−j)² | Right | Direct expansion. It is the only fact about the page points that is used. |
| Contact group 1, tie | Right | The reading is y + 2ω_z. |
| Contact group 2, pages | Right | At d = 0 the three half spaces leave only Y = 0. For d > 0 the cones over convex sets leave exactly the page points. A cone over U escapes along (u, 1) because averages of points of U stay in U. |
| Contact group 3, floor | Right | Below height one the point X must be on a wall. At height one it may be anywhere in the plan. |
| Contact group 4, discs | Right | On page k the sign of h is the sign of 2(k−j)² − 1. So the test acts on page j at every positive height and nowhere else. |
| The space P₁ after four groups | Right | On page j these are the walls inside Ω_j at all heights, and the lid Ω_j at height one. |
| Contact group 5, windows | Right, repair R1 | For k ≠ j the blocked points lie strictly inside the hall, at heights below one. Those poses are already forbidden. On page j the blocked wall points lie on one step and at heights strictly between zero and one. |
| Each wall square with a hole collapses to its sides | Right | The square meets the rest of the space in its four sides only. At height zero different pages meet, but only along the floor walls. |
| P collapses to the floor walls with one disc per page | Right | The lid stays attached along the top sides. |
| The presentation read from left to right | Right | Contract the disc of page 0. The boundary of Ω_j replaces the arc of each open room by its outer arc. |
| Every connected complex | Right | Each letter room lies on one disc of the first two kinds and is crossed once, so it cancels. Then each g⁻ cancels. Sliding the other discs along this retraction keeps the homotopy type. Empty words and generators that occur in no word cause no trouble. |
| Several components | Right, repair R3 | The page points must be different for all pages of all components. The common numbering does this. |
| From homotopy type to an embedded copy | Right | 2·2 + 1 ≤ 6 gives an embedding in general position, and the homotopy extension property gives the strong retraction. |
| Rods: overlap exactly when the reading is in O | Right | The second rod is the negative of the first, so the blocked displacements are the interior of Q + [0, 20B]e. |
| Assembly: only the two rods of one field can meet | Right | I rechecked every pair: rods, vertical pieces, local slabs, columns, common slabs and the box. The sizes are chosen in the order W, body outline, B, H, R, and no choice depends on a later one. |
| Trim formula with a true rotation | Right | The trimmed rods meet exactly when the formula gives at least t. The limit is piecewise linear and vanishes exactly on P. |
| Errors of size 1/R, also for slopes | Right | Support functions of bounded sets are Lipschitz, so the turned normal costs 1/R as well. |
| Stability | Right | The argument by contradiction uses the rod that is worst at the lower point and the normal that is best at the upper point. In the limit both agree with the piecewise linear function along the whole segment, so the slope is one. |
| Consequences for groups and algorithms | Right | They use the theorems of Novikov and Boone, and of Adian and Rabin. The construction can be computed because each candidate for R can be tested. |
| One is optimal except for a point | Right | A room without a loose part has one pose. |

Not examined: the dimension count for complexes of dimension four, which is a separate note, and the numbers of rods in the table.

## 4. Repairs

**R1, sizes of the windows.** The text first chooses μ and η so that X stays within 1/4 of the wall midpoint, and then chooses r. But r also moves X. Ask for 1/8 first and then take r below 1/8, with r below 1/2 so that the lids stay untouched. Better, use one explicit choice for the whole plan:

$$E=8(m+1)^2,\qquad \mu=\eta=\frac1E,\qquad r=\frac{1}{32(m+1)^3}.$$

Put q = 4(m+1), so that rE = 1/q. Let c be the left end of step j in room p. The station of the window reads Ex − u and Ey − v, up to the common factor E − 1. In these readings the window forbids |A₁| < 1/q, |A₂| < 1/q and d < 1/2 + r together, where

$$A_1=Ex-u-E(c+\tfrac12)+j(1-d),\qquad A_2=E(y+j^2)-v+\tfrac12-j^2d .$$

On page k, where (u, v) = d(k, 1−k²), one line of algebra gives

$$E\,\nu_j\cdot(X-X^*)=2jA_1+A_2-d(k-j)^2+(d-\tfrac12)(4j^2+1).$$

* For k ≠ j the last two terms are at most −1/2 + r(4j²+1), which is below −1/2 + 1/(8(m+1)). The first two are below (2j+1)/q, which is at most 1/2 − 1/(4(m+1)). So the sum is below −1/(8(m+1)) and X is on the hall side of step j. Also |x−x*| and |y−y*| are at most 1/8, so X is inside the hall.
* For k = j and X on the wall the left side is zero. Hence |d − 1/2| < (2j+1)/(q(4j²+1)), which is less than 1/2, and the hole stays away from height zero and height one.

These sizes do not depend on the lists. They also serve page 0, so the contact part of the theorem holds for arbitrary lists S₀, …, S_m. Only the last step, reading the presentation, needs S₀ to be empty.

**R2, cover lemma.** The lemma covers a union of cells of a line arrangement. The plane without the points b_j is such a union only if every b_j is a corner of the arrangement. Add lines through them. The explicit cover in section 5 avoids the lemma.

**R3, several components.** Windows are made for j ≥ 1 only. So page 0 must belong to one component and have the empty list. The other components need their own page with an empty list at some other number. With the sizes in R1 one can also make windows for page 0 and drop the condition.

## 5. An explicit list of contacts

This list replaces the general covers by formulas. It is the one I tested, and it is the one I use for the Lean version. Let L = n(m+2)+1. Column c is the strip c < x < c+1, and line c is the straight piece of the top of the hall above it.

* **Plane without the page points.** Use u < 0, u > m, the strips i < u < i+1, the half planes ν_j·Y > 1+j², and the sets j−1 < u < j+1 with ν_j·Y < 1+j².
* **Outside a union Ω.** Use x < 0, x > L, y below the floor of the hall, y > 1, the two corner sets at x < 1 and x > L−1 above the first and last line, one set above the line of each closed column, and one set above both lines for two neighboring closed columns.
* **Open tiles.** In the hall use one set below the line of each column and one below both lines of two neighboring columns. In the rooms use the same sets above the lines and below y = 1.

With these covers the number of rod pairs is exactly

$$26+10m+n(2m^2+10m+10)-(2m+2)\sum_j|S_j| .$$

The three rooms need 182 pairs with this list. The note's own list has 172 for the same plan, so this formula is a bound and not the best count.

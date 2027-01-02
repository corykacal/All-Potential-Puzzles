# One reading, two readings, directed prices and minimum travel

Checker for everything below: `python3 -B lab/test_one_reading_cases.py`, under a minute. The tree search for larger n is
`python3 -B lab/test_one_reading_cases.py trees 10` (minutes, needs scipy).

## one_reading_ratio, first sentence (research/universal/one_dial_review.md, E1)

**Verdict: SURVIVED. The index entry should name one hypothesis.**

Exact claim. Let n ≥ 3 and let the n corners carry the cyclic distance. Let g be a semialgebraic reading on the filled n-gon. Let c_2
be the largest least travel along a side, and c_1 the least quotient of travel by cyclic distance over all pairs of corners. Then
c_2/c_1 is at least min(floor(n/2), n/3+1), and some reading attains this. Only corners count. Scaling is free. Since travel
obeys the triangle inequality, c_2/c_1 is exactly the distortion of the n-cycle in a tree metric, extra branch points allowed.

*The two versions of the question have the same answer.* A reading on the disc gives a tree metric. Conversely let T be any finite metric
tree with n marked points, planar or not. Map side i of the polygon along the path of T from mark i to mark i+1, extend this map over the
disc, and compose with a function on T that has slope one or minus one on every edge. Travel between two corners is then at least their
distance in T, and each side costs exactly its distance in T. So this reading has a factor no larger than that of T.

*Search.* A separate program hangs the corners on a tree one at a time and solves a linear program for the edge lengths.

| Trees | n | Result |
|---|---|---|
| All binary shapes, nothing skipped | 4 to 8 (3, 15, 105, 945, 10395 shapes) | minimum equals the formula |
| All shapes, a partial tree dropped once its factor reaches the bound | 4 to 10 | no tree below the formula |
| Trees in cyclic order, same method | 4 to 12 | minimum equals the formula |

Edge lengths may be zero, so binary shapes cover all trees. In the second row the formula itself was used as the bound. The program then
reports "no tree found", which is the expected result of a complete search and not an early stop. With the bound raised by 1/1000
the same search returns the formula itself for n = 8, 9 and 10 (4.3333 at n = 10, after 67182 programs). The programs use floating point with tolerance 1e-7.
All 19683 readings with heights 0, 1, 2 on a filled square coned over a rim of eight points give factor at least 2, and 2 occurs.

*Proof.* Each step of the lower bound and of the half-circle lemma was read again. No gap was found. Two points that need care are correct:
two of the three points may lie on one side, and for odd n the index gap of two antipodal points is (n-1)/2 or (n+1)/2.

*Published results.* Rabinovich and Raz (1998) give the lower bound n/3 - 1 for trees with any number of extra points, as quoted in
[lecture exercises by Gupta](https://conferences.mpi-inf.mpg.de/adfocs08/Gupta-ex1.pdf). The formula agrees with it and is larger by
at most 2. It does not follow from it. The same exercises give n - 1 for trees on the n corners alone. That is a different question,
because the trees here may have extra branch points. No earlier source was found for the exact constant. The search was short.

## one_reading_ratio, second sentence (one_dial.md Theorem 1.2)

**Verdict: WRONGLY STATED.** The theorem in the note is about least travel in each class of plays. The index entry leaves this out,
and then it is false.

*Smallest example.* One state and one command a with a^4 filled. The universal cover has a 4-cycle as its graph, which is no block
graph. There is only one state, so every reading gives the only distance, 0, exactly.

*Example without loops or repeated edges.* Take the complete graph on states 0, 1, 2, 3 and fill only the triangles 012 and 123. Let the
reading be 1 at the states and 0 on the lines that join the middles of the sides of each filled triangle, and 0 at the middle
of the open edge 03. It is linear between. Every two states are at travel exactly 2, so one reading is exact for the distance between
states. In the universal cover the two triangles form a diamond whose tips are not adjacent, because 03 is not filled. So the cover is
not a block graph. By hand: with both triangles in the cover the sums of opposite distances are 1+2, 1+1 and 1+1.
The checker computes the travel on the triangulated complex, and the cover by reducing edge paths.

The review note already has an example of this kind (R4), so no theorem is affected. On the complete graph with four states the
cover is a block graph with 0, 1, 3 or 4 filled triangles and not with 2.

*Search for the corrected statement.* All 88 connected labelled graphs on 3 and 4 states with every choice of filled triangles, and 843
random ones on 5 states (295 of them not block graphs). The four-point condition near every state of the cover held exactly when the
reading above was exact class by class. Distances up to 4 were compared. Open cycles, whose cover is infinite, are included.
Necessity and sufficiency in the note were read again and no gap was found.

*Third hypothesis.* The review note says in E4 that merely continuous readings escape both sentences. E4 was not checked here. The entry must
say "semialgebraic" in any case, because the proof uses it.

*What depends on it.* No other index entry names `one_reading_ratio` as a need. `tree_distortion` in index/known.md points to the first
sentence only.

Old text of `says`:
> The best factor for one reading on a filled n-gon is min(floor(n/2), n/3+1) for n at least 4. One reading is exact exactly when the graph of the universal cover is a block graph.

New text of `says`:
> The best factor for one semialgebraic reading between the corners of a filled n-gon is min(floor(n/2), n/3+1) for n at least 3. One such reading can be exact in every class of plays exactly when the graph of the universal cover, without loops and repeated edges, is a block graph.

New text of `limits`:
> For the distance between states alone the block graph condition is sufficient but not necessary. The complete graph on four states with two filled triangles has an exact reading and fails it. The proof was read a second time, and all trees were searched for n up to 10.

## directed_price (one_dial.md Theorem 3)

**Verdict: WRONGLY STATED.** The first half is true. The second half, "directed prices obey the same four-point limit", is false.

*Smallest example.* A line with states 0, 1, 2, 3. The reading is the position, upward travel costs 1 and downward travel costs 0. Then
d(0,2)+d(1,3) = 4, while d(0,1)+d(2,3) = 2 and d(1,2)+d(3,0) = 1. The four-point inequality would need 4 ≤ 2. The region has no hole.
With repeated points two states are enough: p = q = 0 and r = s = 1 give 2 against 0 and 1.

*Why.* With rates a and b the price is (a+b)/2 times the travel plus (a-b)/2 times the change of the reading. The three pairings in the
inequality have different start and end points, so the changes do not cancel. They cancel in the round trip. Theorem 3 of the note never claims the
directed inequality, and its four parts were read again without a gap. So only the index entry changes.

*Search.* For 150 random readings and rates on a filled square the two-way price d(p,q)+d(q,p) always obeyed the inequality. The one-way
price broke it in 128 of them. Nothing in the index names `directed_price` as a need.

Old text of `says`:
> A price from one reading with different rates up and down is a symmetric distance plus a potential difference, so directed prices obey the same four-point limit.

New text of `says`:
> A price from one real reading with different rates up and down is a symmetric distance plus a potential difference. So on a region without holes the price of a round trip, there and back, obeys the four-point limit. The one-way price need not.

## two_readings (one_dial.md Theorem 2, one_dial_review.md R2)

**Verdict: SURVIVED, and the proof gives more.**

*Search.* The explicit readings of R2 on 30 complexes of dimension 0 to 4, among them one point, one edge, a solid simplex in each
dimension up to 4, mixed dimensions with open edges, and a filled octagon. For each start x (118 in all) let t be the distance from x
to the foot point in the graph, and let the potential be t, cut off below at h_2 and above at 2N - h_2. The checker verifies on every edge of the subdivision that
t changes exactly as much as h_1. So the potential never changes faster than the larger of the two readings. This is an exact lower
bound and not a sample of paths.

*Stronger statement.* A path that stays in the collar has V(h_1) ≥ d, and any other path has V(h_2) ≥ 2N ≥ d. So already the **larger** of
the two variations is at least the distance, and a shortest edge path attains it with V(h_2) = 0. The same two readings are therefore
exact if travel is charged by the sum, by the maximum, or by the length of the joint motion in the plane.

Optional addition after the proof of Theorem 2 in one_dial.md:
> The proof bounds the larger of the two variations. So the same readings are exact for the sum, for the maximum and for the Euclidean length of the joint motion.

## minimum_travel (exact_travel.md)

**Verdict: WRONGLY STATED in the index. The theorems of the note SURVIVED the cases tested.**

The entry leaves out three hypotheses of Theorems 1 and 2.

1. The meters are linear and span all three directions, so there are at least three. Without this the sentence is false in the
   empty case: with no meter at all every condition on meters holds, and the paths between two points of a hollow cube form the
   loop space of a sphere, which has higher homotopy. Ranks one and two are not treated by these theorems.
2. "Minimum" means the straight-line value |l(b)-l(a)|, not the least travel possible in the housing. Section 7 of the note says that
   housings with forced reversals are not covered. No counterexample for that reading was found or searched for.
3. The solution space has the homotopy type of a finite complex. Near the minimum a countable complex is enough, and what is proved is
   that the map from a smaller budget to the larger one is zero on higher homotopy.

*Search.* The window lemma for 2 gates on a 3 by 3 board and 3 gates on a 2 by 2 board, with random planar sets, rings, one-dimensional parts
and random step boxes: 91 components. None had homology above the number of gates. Every component with first Betti number 0 had
no other homology, which a poly-free group requires. Coefficients are in the field with two elements. This tests a consequence only. Only one
component had a second Betti number above 0, so the test is a light one. The proof of the lemma and the sphere example in
section 5 were read step by step, and no gap was found. Sections 3 and 4 were read but not tested.

Old text of `says`:
> With every meter at its exact minimum the solution space has only aspherical components with poly-free groups. Near the minimum higher homotopy dies. Four meters with three at the minimum already give every sphere.

New text of `says`:
> Let at least three linear meters span space, each capped at its straight-line minimum. If the solution space has the type of a finite complex, all its components are aspherical with poly-free groups. Just above the minimum every sphere of dimension two or more shrinks inside a slightly larger budget. Four meters with three at the minimum already give every sphere.

New line `limits`:
> Housings that force extra travel are not covered, nor are meters that span only one or two directions.

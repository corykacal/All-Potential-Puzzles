# Filing sheet: exact travel

Files: `research/universal/exact_travel_review.md`, `proofs/ExactTravel.lean`, `lab/exact_travel_check.py`.

**Outcome.** `minimum_travel` goes from `draft` to `reviewed` once the corrections below are in the note. The note serves step C. It contains nothing about word length, so it is not the first step of E. That step is `windowed_distance`, already `reviewed`. Its discrete core is now in Lean (`least_travel_words`).

## New entries for index/theorems.md

Place the first after `minimum_travel` and the second after `windowed_distance`. The replaced entry `minimum_travel` is among the corrections below.

```
### minimum_travel_cubes
- status: written
- where: research/universal/exact_travel_review.md
- says: In a housing made of unit cubes, faces, edges and corners, with the meters x, y and z at the minimum, every component of the solution space is aspherical with a poly-free group. No assumption on its shape is needed. For any housing the assumption can be weakened from a finite complex to any complex.
- limits: Start and finish are grid points. In dimension four it fails, since the hollow cube gives a sphere. One reading only.
- for: C
- needs: minimum_travel cube_chains

### least_travel_words
- status: lean
- where: proofs/ExactTravel.lean `least_travel` `least_length` `budget` `caps` `play_word` `word_play` `raw_short`; research/universal/exact_travel_review.md
- says: On tracks for commands that act as partial one-to-one maps, the least travel over all plays between two seats is the price of a letter times the length of the shortest word. The same holds for every budget and for separate caps on several meters. Plays may turn back, jitter, change tracks below the slits and cut across the tip above them. A meter that also counts near the tip lets a cheaper play through. `class_price` has the equality for walks that pay one for every step, also class by class.
- limits: Plays are finite lists of positions with whole-number heights. Loops of plays and solid parts are not treated. `windowed_distance` has them in a written proof.
- for: E
```

## index/lean.csv

```
ExactTravel,least_travel least_length budget caps play_word word_play raw_short exact_minimum near_minimum clock,Least travel over all plays is the price of a letter times the shortest word length even when plays cut corners outside the slits; a meter is at its straight-line minimum exactly when its reading is monotone,,E C
```

## index/known.md

```
### graphs_of_spaces
- cite: Hatcher, Algebraic Topology, Theorem 1B.11, https://algebraic-topology.readthedocs.io/en/latest/ch1/additional-topics/k-g-1-spaces-and-graphs-of-groups.html
- says: Glue aspherical spaces along aspherical spaces whose loops stay independent on both sides. The result is aspherical, and the groups of the pieces embed in its group.
- read: section 1.B
- gives: The engine of minimum_travel. It needs pieces that embed, which fails for sections of dimension three.
- use: Prove that a solution space has no spheres by cutting it along one level at a time.
- for: C
- where: research/universal/exact_travel.md; research/universal/exact_travel_review.md

### cube_chains
- cite: Ziemiański, Spaces of directed paths on pre-cubical sets II, https://arxiv.org/abs/1901.05206, and Directed path spaces via discrete vector fields, https://arxiv.org/abs/1708.02055
- says: The space of directed paths between two corners of a cubical complex is homotopy equivalent to the complex of its cube chains (Theorem 7.6 of the first). For a complex in a finite grid it is equivalent to a complex with finitely many cells, which are counted (Theorem 8.10 of the second). Raussen and Ziemiański computed the homology for grids without solid cells, quoted as Theorem 1.1 in https://arxiv.org/abs/1512.05978.
- read: statements
- gives: A finite model of the solution space of any housing made of cubes when x, y and z are at their minimum. It makes the assumption of minimum_travel automatic there. None of these sources states that the components are aspherical in dimension three.
- use: Compute solution spaces at minimum travel exactly, as lab/exact_travel_check.py does.
- for: C
- where: research/universal/exact_travel_review.md

### poly_free_subgroups
- cite: Hermiller and Šunić, Poly-free constructions for right-angled Artin groups, https://arxiv.org/abs/math/0505666, Proposition 2.2
- says: A subgroup of a poly-free group of length N is poly-free of length at most N.
- read: definition and Proposition 2.2
- gives: The last step of minimum_travel. The groups have no torsion, and every nontrivial one maps onto the integers.
- for: C
- where: research/universal/exact_travel_review.md

### no_three_equal
- cite: Khovanov, Real K(pi,1) arrangements from finite root systems, Math. Res. Lett. 3 (1996), quoted in https://arxiv.org/abs/0909.0720, section 1
- says: The space of n points on a line with no three equal is aspherical.
- read: secondary
- gives: An earlier example of planar sections giving aspherical spaces. It does not cover housings or meters.
- for: C
- where: research/universal/exact_travel.md
```

## index/dead_ends.md

```
### small_surplus_as_minimum
- tried: Treat every surplus below some fixed size like the exact minimum of travel.
- why: Shrinking a housing shrinks its surplus. For every positive surplus and every sphere some housing has that sphere as its solution space.
- where: research/universal/exact_travel_review.md; research/universal/exact_travel.md
- instead: minimum_travel, where the distance from the minimum depends on the housing.
- for: C
```

## research/families.csv

```
exact_minimum,Only aspherical solution spaces at minimum travel,universal/exact_travel.md,Statements,motion,compact polyhedron in three-space with at least three independent travel meters,translate without turning any meter back,homotopy type of all successful paths,exclude spheres and torsion,travel on every meter,proof,if the solution space has the type of a finite complex every component is aspherical with poly-free group,type of a complex assumed except for cubical housings and no explicit distance from the minimum,height_fibers no_fixed_meters
exact_words,Least travel is shortest word length,../proofs/ExactTravel.lean,theorem least_travel,graph,tracks for partial injections with slack at the seats and at the tips,slide turn back or cut a tip,windowed travel meters,reach a chosen seat,least windowed travel,lean,least travel over all plays is twice the full reading times the shortest word length with separate caps,finite lists of positions and no solids or loops,windowed_distance peak_formal
```

## Exact corrections to existing files

Each old text occurs exactly once in the named file.

### 1. research/universal/exact_travel.md

Old:

````
**Status: PROVED UNDER HYPOTHESES** (impossibility for all housings when every meter is at, or sufficiently near, its straight-line minimum, and at least three meters are independent). **The full question C remains OPEN.** The class is sharp in this sense: relaxing one meter by a large budget gives spheres of every dimension (section 5).
````

New:

````
The theorems hold for all housings when every meter is at, or sufficiently near, its straight-line minimum and at least three meters are independent. A [second reading](exact_travel_review.md) checked them, and its repairs are in the text. The class is sharp in this sense: a surplus in one meter gives spheres of every dimension (section 5). For meters with any surplus, [no fixed number of meters](travel_meters.md) reaches every solution space.
````

### 2. research/universal/exact_travel.md

Old:

````
Nothing is Lean checked. The proofs are written proofs. One consequence has a small exact computer check.
````

New:

````
The proofs are written proofs. [`ExactTravel.lean`](../../proofs/ExactTravel.lean) proves the first step for plays recorded as finite lists: a meter is at its minimum exactly when its reading is monotone. Consequences were tested on small cases by [one program](../../lab/exact_travel_check.py) and [an earlier one](../../lab/unified/C2_check_two_gates.py).
````

### 3. research/universal/exact_travel.md

Old:

````
that type is aspherical. If it is the type of a finite complex, its fundamental groups are poly-free.
````

New:

````
that type is aspherical and its fundamental groups are poly-free.
````

### 4. research/universal/exact_travel.md

Old:

````
**Consequence.** No number m of meters makes this regime universal. It never gives S^2,
````

New:

````
**Consequence.** No number m of meters makes the exact minimum universal, and the same holds for types that are stable near the minimum. They never include S^2,
````

### 5. research/universal/exact_travel.md

Old:

````
This includes closed hyperbolic 3-manifolds that are rational homology spheres, although these are aspherical.
````

New:

````
This includes closed hyperbolic 3-manifolds that are rational homology spheres, although these are aspherical. How near is near enough depends on the housing. Shrinking the housing of section 5 makes its surplus as small as desired, so no fixed positive surplus can replace d'.
````

### 6. research/universal/exact_travel.md

Old:

````
 (i) every component of f^{-1}(D) is aspherical, and (ii) each such component is pi_1-injective in E.
Taking D large, E itself is aspherical.
````

New:

````
 (i) every component of f^{-1}(D) is aspherical, and (ii) each such component is pi_1-injective in E,
and if (iii) every component of E has a poly-free fundamental group. Taking D large, E itself is aspherical.
````

### 7. research/universal/exact_travel.md

Old:

````
This intersection varies continuously in Hausdorff distance, as parallel polytopes do.
````

New:

````
These fibres are the slices of the polytope {(x,q): q in S, q-x in C} over the points x=f(e) of its projection S-C. Slices of a polytope vary in a Lipschitz way in Hausdorff distance over the projection (Walkup and Wets, *A Lipschitzian characterization of convex polyhedra*). For general convex sets this can fail.
````

### 8. research/universal/exact_travel.md

Old:

````
This is a finite graph of spaces. All vertex
````

New:

````
This is a finite graph of spaces, with one vertex for each component of an E'_T or E'_I and one edge for each component of an E'_J. All vertex
````

### 9. research/universal/exact_travel.md

Old:

````
The image is a subgroup of a poly-free group, hence poly-free. QED
````

New:

````
The image is a subgroup of a poly-free group by (iii) for E, hence poly-free. This is (iii) for E'. QED
````

### 10. research/universal/exact_travel.md

Old:

````
If all small inclusions are equivalences, pi_k(X_d)=0 and pi_1 embeds in pi_1 of a component of X_N. QED
````

New:

````
If all small inclusions are equivalences, pi_k(X_d)=0 for k>=2, and pi_1 embeds in pi_1 of a component of X_N, so it is poly-free. QED
````

### 11. research/universal/exact_travel.md

Old:

````
I have not proved that forgetting the bookkeeping is a homotopy equivalence. Variation is not continuous in uniform distance, so there is no obvious continuous section.
````

New:

````
I have not proved that forgetting the bookkeeping is a homotopy equivalence. In general it has no continuous section. If the cap exceeds the travel of a play g by e, plays with jitter of total size e early on and plays with the same jitter late can both converge to g. Their bookkeeping is forced and has two different limits.
````

### 12. research/universal/exact_travel.md

Old:

````
## 8. Which way does the full question go?

Open. My estimate leans slightly to YES, with low confidence.

* For YES: near the minimum, extra meters never help, so the obstruction there says nothing about surplus. With surplus, spheres of all dimensions cost a bounded number of meters, and so do tori of all dimensions. Every fixed dimension of target has a constant (universal_layers.md). I found no homotopy invariant (torsion, cup length, category against connectivity, Steenrod or Massey operations, rational growth) that an argument bounds by m for all housings. The injectivity behind section 2 is lost at section dimension three.
* For NO: only m extra real numbers can be remembered, and known universal designs use more meters as dimension grows. A proof would need an invariant of unboundedly long chains of sections of dimension 2+m.
* A useful next test is one surplus meter with the others at their minimum: three-dimensional sections of a special form. It already contains all spheres. Whether it contains RP^2, or every finite 2-complex, is not decided here.
````

New:

````
## 8. The full question

No fixed number of meters reaches every finite complex once surplus is allowed ([travel_meters](travel_meters.md), `no_fixed_meters`). The obstruction there uses closed hyperbolic manifolds of growing dimension. The obstruction here is different: near the minimum extra meters never help, whatever their number. With surplus, spheres of all dimensions cost a bounded number of meters, and so do tori of all dimensions, so neither family gives a bound. A useful next case is one surplus meter with the others at their minimum. Whether it contains RP^2, or every finite 2-complex, is not decided here.
````

### 13. research/universal/exact_travel.md

Old:

````
`python3 C2_check_two_gates.py 2 60`, `... 3 30`, `... 5 40`, `... 6 150`
````

New:

````
`python3 lab/unified/C2_check_two_gates.py 2 60`, `... 3 30`, `... 5 40`, `... 6 150`
````

### 14. research/universal/exact_travel.md

Old:

````
Khovanov's theorem that real no-three-equal arrangement complements are aspherical, recalled and not checked against the source, is similar in spirit.
````

New:

````
Khovanov's theorem that real no-three-equal arrangement complements are aspherical ([quoted here](https://arxiv.org/abs/0909.0720), section 1) is similar in spirit.
````

### 15. research/README.md

Old:

````
[At minimum travel](universal/exact_travel.md) |
````

New:

````
[At minimum travel](universal/exact_travel.md) · [Second reading](universal/exact_travel_review.md) |
````

### 16. research/universal/travel_meters_review.md

Old:

````
Its section 8 leans, with stated low confidence, toward a constant number of meters for all types. The theorem refereed here refutes that guess. No theorem of C2 is affected.
````

New:

````
An earlier version leaned toward a constant number of meters for all types. The theorem refereed here refutes that guess. No theorem of that note is affected.
````

### 17. index/theorems.md

Old:

````
### minimum_travel
- status: draft
- where: research/universal/exact_travel.md
- says: With every meter at its exact minimum the solution space has only aspherical components with poly-free groups. Near the minimum higher homotopy dies. Four meters with three at the minimum already give every sphere.
- for: C
````

New:

````
### minimum_travel
- status: reviewed
- where: research/universal/exact_travel.md; research/universal/exact_travel_review.md; proofs/ExactTravel.lean `exact_minimum` `near_minimum`
- says: Let at least three independent travel meters all stand at the least travel that the two ends allow. If the solution space then has the shape of a finite complex, its components are aspherical with poly-free groups, so it is never a sphere of dimension two or more. Near the minimum all higher homotopy dies. Four meters with three at the minimum already give every sphere.
- limits: How near is near enough depends on the housing and is not computed. The shape of a complex is assumed. Lean has only the first step, that a meter at its minimum has a monotone reading.
- for: C
````

### 18. research/open_questions.md

Old:

````
| [Departure and hidden starts, second reading](universal/hidden_start_games.md) | The notes on hidden starts, [tracking fibers](universal/tracking_fibers.md), [exact travel](universal/exact_travel.md) and [limits of departure](universal/departure_limits.md) contain written arguments that only their authors have checked. | (B C D E) Check each argument from its definitions, starting with the first step that other entries need. Record the outcome in the entry status. |
````

New:

````
| [Departure and hidden starts, second reading](universal/hidden_start_games.md) | The notes on hidden starts, [tracking fibers](universal/tracking_fibers.md) and [limits of departure](universal/departure_limits.md) contain written arguments that only their authors have checked. [Exact travel](universal/exact_travel.md) has passed a [second reading](universal/exact_travel_review.md). | (B D) Check each argument from its definitions, starting with the first step that other entries need. Record the outcome in the entry status. |
| [Minimum travel without an assumption on shape](universal/exact_travel_review.md) | With all meters at the minimum, a solution space that has the shape of a complex is aspherical (`minimum_travel`). Housings made of unit cubes with the meters x, y and z always have such a shape (`minimum_travel_cubes`, one reading). | (C) Decide whether the solution space has the shape of a complex for every polyhedral housing. First show that plays close to a given play through a corner of the housing can be drawn together without turning any meter back. Then find an explicit distance from the minimum for Theorem 2. |
````

## Notes for the editor

* Row 24 of the open questions names four notes. The replacement above removes only exact travel. If the readings of the other notes are filed at the same time, merge the rows.
* In `INDEX.md` the row for step E can add `least_travel_words` beside `windowed_distance`.
* `research/open_questions.md` still suggests replacing 2d by d+1 for the sharp number of meters. This task did not touch that.

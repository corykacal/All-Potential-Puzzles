# How to merge the second reading of manifold_bars

Files to copy. Nothing existing is replaced.

* `research/manifold_bars_review.md` to `research/universal/manifold_bars_review.md` (links are written for that place)
* `lab/manifold_bars_review.py` and `lab/test_manifold_bars_review.py` to `lab/` (standard library, about 5 seconds)
* `patched/manifold_bars.md` is the reviewed note with every repair already pasted in. Use it as `research/universal/manifold_bars.md` in place of the copy in `/home/user/swarm/manifold_bars/research/`. Section (h) lists each change, in case the note is edited by hand.

There is no Lean file. `scratch/` holds the solver runs and a solver library. Do not copy it.

Verdict: RIGHT AFTER REPAIRS. The four entries of `manifold_bars` get status `reviewed`. The new entry `three_parts_every_genus` is `written`.

## (a) Entries for index/theorems.md (these replace the entries in manifold_bars/INTEGRATE.md)

~~~
### half_the_bars
- status: reviewed
- where: research/universal/manifold_bars.md; research/universal/manifold_bars_review.md; lab/manifold_bars.py `independent_tori`
- says: N straight bars with rules on pairs have no cohomology above degree N/2, with any coefficients and for continuous motion too. With 2d bars and studs, the homology in degree d is free with one torus, a product of d flat rings, for every independent choice of a splitting into pairs and a hole for each pair. So a closed d-manifold needs at least 2d bars, and with exactly 2d bars it is such a torus, also as a piece of a larger space or when only the homotopy type is asked for.
- limits: One coordinate per part. With rules on r bars at once the bound is N(1-1/r), which is sharp. Branched tracks escape it.
- for: M limit bound

### five_bars_every_genus
- status: reviewed
- where: research/universal/manifold_bars.md; research/universal/manifold_bars_review.md; lab/manifold_bars.py `genus_machine`
- says: Every closed orientable surface of genus at least two is the exact pose space of five straight bars with contacts between pairs, and four bars never give one. Four bars have three positions and the fifth has 2g-1, with 3g-1 studs. The torus needs four bars, the sphere is impossible.
- limits: Ideal slots give the surface itself, positive clearance gives a thickening of the same shape. The least travel is not known.
- for: M bound example
- needs: half_the_bars

### three_parts_every_genus
- status: written
- where: research/universal/manifold_bars_review.md; lab/manifold_bars_review.py `two_wheels_one_bar` `one_wheel_three_bars`
- says: In the bound of half_the_bars a wheel counts as two bars and a bar with only two positions counts nothing. This holds for every shape of collision between two parts and for homotopy retracts. So a closed orientable surface of genus at least two needs bars plus twice the wheels to be at least five, and five bars, three bars with a wheel, and one bar with two wheels each do every genus. From bars alone it needs at least 15 positions in all, which 3,3,3,3,3 attains. Two dials with four settings and a slide with three, with three forbidden pairs, give genus two with 38 poses.
- limits: Straight and circular tracks only. Two parts on branched tracks already give every orientable genus from one on. Not read a second time.
- for: M bound example
- needs: half_the_bars guide_limit

### halfway_rule
- status: reviewed
- where: research/universal/manifold_bars.md; research/universal/manifold_bars_review.md; lab/manifold_bars.py `graph_machine` `hochster`
- says: Three-position bars in which two bars that are not joined in a graph are never both halfway have as pose space the real moment-angle complex of the clique complex. Closed plays are the commutator subgroup of the right-angled Coxeter group. A ring of n bars is a closed surface of genus 1+(n-4)2^(n-3). Twelve bars on the faces of a dodecahedron give a closed hyperbolic three-manifold of 4096 right-angled dodecahedra with 69632 poses and Betti numbers 1, 935, 935, 1.
- limits: Known mathematics read as a machine. For a homology sphere that is not a sphere the pose space is only homotopy equivalent to a closed manifold.
- for: M example
- needs: coxeter_complexes

### each_twice
- status: reviewed
- where: research/universal/manifold_bars.md; research/universal/manifold_bars_review.md; lab/manifold_bars.py `reduce_play`
- says: Under the halfway rule a play that flips every bar exactly twice can be shrunk exactly when no two bars that are not joined take turns. In general a play can be shrunk exactly when exchanges of joined bars and cancellations empty it.
- for: word example
- needs: halfway_rule
~~~

## (b) Rows for index/lean.csv

None.

## (c) Rows for research/families.csv

Keep the five rows of `manifold_bars/INTEGRATE.md`. In `small_surfaces` replace the limit by: `completeness rests on two separate solver searches and the second also covers surfaces that are only a piece of the space`. Add:

~~~csv
wheels_and_short_bars,What counts toward a surface,universal/manifold_bars_review.md,Repair 3: wheels count twice and two-position bars count nothing,motion,straight bars and wheels with rules on pairs,continuous joint motion or unit steps,all positions,find which closed manifolds occur,bars plus twice the wheels,proof,a closed d-manifold needs bars with three positions plus twice the wheels to be at least 2d and equality gives only tori,one coordinate per part and no branched tracks,half_the_bars guide_limit
two_dials_slide,Two dials and a slide,universal/manifold_bars_review.md,Try it: two dials and a slide,motion,two dials with four settings and a slide with three positions,turn or slide one part by one step,all positions,find a play that cannot be shrunk,number of parts,proof,38 poses form a closed surface of genus two and 4(g-1) settings on one dial give genus g,ideal dials and nothing is built,wheels_and_short_bars bars_every_genus
~~~

## (d) Entries for index/known.md (besides coxeter_complexes and state_complexes)

~~~
### surfaces_in_products_of_graphs
- cite: Koyama, Krasinkiewicz, Spiez, Embedding compacta into products of curves, https://arxiv.org/abs/0712.3470, with theorems of Kuperberg and Cauty, and Generalized manifolds in products of curves, https://arxiv.org/abs/0802.3343
- says: Every closed orientable surface except the sphere embeds in a product of two graphs. A closed surface without orientation does so exactly when its genus is at least six. A closed n-manifold in a product of n curves has first Betti number at least n, and equality gives the torus.
- gives: Two parts on branched tracks with one rule between them have every orientable surface from the torus on as position space. It says nothing on straight tracks, where five bars are needed.
- for: M
- where: research/universal/manifold_bars_review.md

### surface_groups_in_graph_groups
- cite: Servatius, Droms, Servatius, Surface subgroups of graph groups, Proc. AMS 106 (1989), https://users.wpi.edu/~bservat/surface.pdf, and Crisp, Wiest, https://arxiv.org/abs/math/0303217
- says: The squares of the n-cube in the directions of neighboring pairs of an n-gon form a closed surface of genus 1+(n-4)2^(n-3), and its group lies in the group of the n-gon. Every surface group except three lies in a right-angled Artin group. For orientable genus at least two the pentagon is enough.
- gives: The ring of n bars in halfway_rule is this surface. The five labels of the pentagon are not five bars, since the labels are circles and the surface is not embedded.
- for: M
- where: research/universal/manifold_bars_review.md

### flag_sphere_vertices
- cite: Gal, Real root conjecture fails for five- and higher-dimensional spheres, Lemma 2.1.14, as quoted in Athanasiadis, https://arxiv.org/abs/0807.4369
- says: A flag triangulation of a sphere of dimension d-1 has at least 2d points, and the octahedral sphere attains this.
- gives: The bound of half_the_bars for the halfway rule. Longer tracks need the duality proof.
- for: bound
- where: research/universal/manifold_bars_review.md
~~~

## (e) Line for the topic table of research/README.md

~~~
| Can straight bars have a closed surface or a hyperbolic manifold as their space of positions? | [Five bars for every genus](universal/manifold_bars.md) · [Second reading, and three parts with wheels](universal/manifold_bars_review.md) · [Machines and homology](../lab/manifold_bars.py) · [Checker](../lab/test_manifold_bars.py) · [Second checker](../lab/test_manifold_bars_review.py) |
~~~

## (f) Changes for research/open_questions.md

Use the three rows of `manifold_bars/INTEGRATE.md` with these changes.

* *Closed surfaces without orientation from straight bars*, middle column, add: "With branched tracks two parts suffice from genus six on (Cauty). A separate search with five bars of three positions, which also looks at pieces of larger spaces, found none."
* *Fewest straight bars for a hyperbolic three-manifold*, middle column, add: "Bars with two positions do not count. With wheels the bound is bars plus twice the wheels at least seven."
* New row:

~~~
| [Second reading of the count with wheels](universal/manifold_bars_review.md) | A wheel counts as two bars, a two-position bar counts nothing, and five is the least count for genus two or more for every shape of collision. Written proof, one reading. | (M bound) Read Theorem A and repair 3 once more. The point to test is the use of unique roots to pass from a torus of finite index to an abelian group. |
~~~

## (g) Entry for index/dead_ends.md (besides the two of manifold_bars)

~~~
### two_position_helper_for_surfaces
- tried: Save a bar or positions in a closed surface of genus at least two by a helper bar with only two positions.
- why: A two-position bar can be deleted. Rules on pairs of the other parts give the same space up to homotopy, so it does not count toward the five.
- where: research/universal/manifold_bars_review.md
- instead: Three positions on each of five bars, or replace two bars by a wheel.
- for: M bound
~~~

## (h) Every change in manifold_bars.md

Each old text occurs exactly once. `patched/manifold_bars.md` has all of them applied.

1. Old:

   > A simple closed curve $c_A$ in $|R_{ij}|$ runs around $A$ inside its ranges.

   New:

   > Let $W$ be the unbounded piece of the plane outside the closure of $A$. Its boundary is a finite plane graph in $\partial A\subseteq|R_{ij}|$, and every edge of it has $W$ on one side and $A$ on the other. This graph separates $A$ from $W$. A smallest part of it that still does so is a simple closed curve $c_A$, with $A$ inside. It lies in the closure of $A$, hence inside the ranges, and every edge of $c_A$ has $A$ on its inner side.

2. Old:

   > If $A_e\neq A'_e$ lies inside that curve, then the curve around $A_e$ encloses a smaller area.

   New:

   > If $A_e\neq A'_e$ lies inside that curve, then so does the curve around $A_e$, since it lies in the closure of $A_e$. The two curves are different, because the inner side of a common edge would belong to both holes. So the curve around $A_e$ encloses a smaller area.

3. Old:

   > So five is the least number, with or without clearance.

   New:

   > So five is the least number. This stays true for every shape of collision between two bars, with or without clearance, and when the surface is only a separate piece of the space or only its homotopy type is asked for ([second reading, Theorem A](manifold_bars_review.md#repair-2-five-bars-are-needed-for-every-shape-of-collision)).

4. Old:

   > From any pose move the halfway bars to 0 and then bring the other bars to 0 one at a time.

   New:

   > From any pose move the halfway bars to the end $-1$ and then bring the other bars to $-1$ one at a time.

5. Old:

   > *(d) If $|P|$ only has the homotopy type of a closed d-manifold $M$, the same bound holds,

   New:

   > *(d) If $|P|$, or a component of it, only has the homotopy type of a closed connected d-manifold $M$, the same bound holds,

6. Old:

   > Bar $i$ slides on its own straight track and has positions $0,1,\dots,m_i$.

   New:

   > Bar $i$ slides on its own straight track and has positions $0,1,\dots,m_i$ with $m_i\ge1$.

7. Old:

   > because $2|I|$ still bounds the number of straight bars involved.

   New:

   > because $2|I|$ still bounds the number of straight bars involved. (For $k\le c$ there is nothing to prove, since $c\le(N+c)/2$.) Equality again gives only tori, so a wheel counts as two bars. A bar with only two positions counts nothing ([second reading, repair 3](manifold_bars_review.md#repair-3-wheels-count-twice-two-position-bars-count-nothing)).

8. Old:

   > All surfaces found are orientable. The checker below confirms the examples and does not repeat the search.

   New:

   > All surfaces found are orientable. A second search with another program gave the same genera and the same least numbers for three positions on each bar, also for surfaces that are only a separate piece of the space. The checker below confirms the examples and does not repeat the search. With bars alone no closed surface of genus at least two has fewer than 15 positions in all. With two wheels and one bar, 11 positions and 38 poses are enough for genus two ([second reading](manifold_bars_review.md)).

9. Old:

   > The searches above found no surface without orientation.

   New:

   > The searches above found no surface without orientation. On branched tracks two parts suffice from genus six on, by a theorem of Cauty ([Koyama, Krasinkiewicz and Spież, Theorem 1.4](https://arxiv.org/pdf/0712.3470)).

10. Old:

   > Theorem 1 is known mathematics in another language. Spaces of this kind and their groups go back to Davis.

   New:

   > Theorem 1 is known mathematics in another language. Spaces of this kind and their groups go back to Davis. The surface of the ring of $n$ bars, with its genus, was found by [Servatius, Droms and Servatius](https://users.wpi.edu/~bservat/surface.pdf) in 1989 as a set of squares of the $n$-cube.

11. Old:

   > Theorem 2 answers a small part of the corresponding question for a fixed number of straight bars.

   New:

   > Theorem 2 answers a small part of the corresponding question for a fixed number of straight bars. The number five belongs to straight tracks. By a theorem of Kuperberg every closed orientable surface except the sphere embeds in a product of two graphs ([Theorem 1.3 there](https://arxiv.org/pdf/0712.3470)), so two parts on branched tracks give every genus from one on.

# How to merge the manifold_bars folder

Files to copy. Nothing existing is replaced.

* `research/manifold_bars.md` to `research/universal/manifold_bars.md` (links are written for that place, next to `guide_limit.md` and `crossbar_retract.md`)
* `lab/manifold_bars.py` and `lab/test_manifold_bars.py` to `lab/` (standard library, about 4 seconds)

There is no Lean file. The `scratch/` folder holds the SAT searches, which need an external solver. It should not be copied.

## (a) Entries for index/theorems.md

Suggested place: a new section `## Closed manifolds from straight bars` after `## Rules between pairs of bars`.

~~~
### half_the_bars
- status: written
- where: research/universal/manifold_bars.md; lab/manifold_bars.py `independent_tori`
- says: N straight bars with rules on pairs have no cohomology above degree N/2, with any coefficients and for continuous motion too. With 2d bars and studs, the homology in degree d is free with one torus, a product of d flat rings, for every independent choice of a splitting into pairs and a hole for each pair. So a closed d-manifold needs at least 2d bars, and with exactly 2d bars it is such a torus, also when only the homotopy type is asked for.
- limits: One coordinate per part. Circular tracks count twice, giving (N+c)/2. With rules on r bars at once the bound is N(1-1/r), which is sharp. Not read a second time.
- for: M limit bound

### five_bars_every_genus
- status: written
- where: research/universal/manifold_bars.md; lab/manifold_bars.py `genus_machine`
- says: Every closed orientable surface of genus at least two is the exact pose space of five straight bars with contacts between pairs, and four bars never give one. Four bars have three positions and the fifth has 2g-1, with 3g-1 studs. The torus needs four bars, the sphere is impossible.
- limits: Ideal slots give the surface itself, positive clearance gives a thickening of the same shape. The least travel is not known.
- for: M bound example
- needs: half_the_bars

### halfway_rule
- status: written
- where: research/universal/manifold_bars.md; lab/manifold_bars.py `graph_machine` `hochster`
- says: Three-position bars in which two bars that are not joined in a graph are never both halfway have as pose space the real moment-angle complex of the clique complex. Closed plays are the commutator subgroup of the right-angled Coxeter group. A ring of n bars is a closed surface of genus 1+(n-4)2^(n-3). Twelve bars on the faces of a dodecahedron give a closed hyperbolic three-manifold of 4096 right-angled dodecahedra with 69632 poses and Betti numbers 1, 935, 935, 1.
- limits: Known mathematics read as a machine. For a homology sphere that is not a sphere the pose space is only homotopy equivalent to a closed manifold.
- for: M example
- needs: coxeter_complexes

### each_twice
- status: written
- where: research/universal/manifold_bars.md; lab/manifold_bars.py `reduce_play`
- says: Under the halfway rule a play that flips every bar exactly twice can be shrunk exactly when no two bars that are not joined take turns. In general a play can be shrunk exactly when exchanges of joined bars and cancellations empty it.
- for: word example
- needs: halfway_rule
~~~

## (b) Rows for index/lean.csv

None.

## (c) Rows for research/families.csv

~~~csv
half_the_bars,No holes above half the number of bars,universal/manifold_bars.md,Half as many dimensions as bars,motion,straight bars with rules on pairs,continuous joint motion or unit steps,all bar positions,find which closed manifolds occur,number of bars,proof,cohomology vanishes above N/2 and with 2d bars the top homology is free on tori that are products of flat rings,one coordinate per bar and the count for circular tracks is N plus c over two,guide_limit guide_rank crossbar
bars_every_genus,Five bars for every genus,universal/manifold_bars.md,Five bars for every genus,motion,five straight bars with studs between pairs,move one bar by one position,all bar positions,make a closed orientable surface of given genus,number of bars,proof,five bars suffice for every genus from two on and four bars give only the torus,the longest bar has 2g-1 positions and nothing is built,half_the_bars guide_limit
halfway_rule,The halfway rule,universal/manifold_bars.md,The halfway rule,motion,three-position bars and a graph,move one bar by one position,all bar positions,make a closed manifold,number of poses,proof,the pose space is the real moment-angle complex and twelve bars on a dodecahedron give a closed hyperbolic three-manifold,known spaces read as a machine with ideal slots,half_the_bars guide_limit
halfway_plays,Plays that flip every switch twice,universal/manifold_bars.md,The test for plays,graph,switches in a ring or lamps on a dodecahedron,flip one switch,order of flips,decide whether a closed play can be shrunk,word length,proof,with every switch flipped twice the play shrinks exactly when no two unjoined switches take turns,the short test needs exactly two flips per switch,halfway_rule
small_surfaces,Smallest five-bar surfaces,universal/manifold_bars.md,Small machines,motion,five bars with three positions and five studs,move one bar by one position,all bar positions,list closed surfaces that occur,number of poses,census,with three positions per bar only genus 2 and 3 and 5 occur with 126 and 140 and 152 poses at least,completeness rests on a SAT solver run for spaces made of closed surfaces only and the checker verifies only the examples,bars_every_genus halfway_rule
~~~

## (d) Entries for index/known.md

~~~
### coxeter_complexes
- cite: Davis, Exotic aspherical manifolds, https://people.math.osu.edu/davis.12/exotic.pdf, and Ilyasova, https://arxiv.org/abs/1909.01879
- says: For a simplicial complex L the union of the faces of a cube parallel to simplices of L has L as the link of every vertex. It is a manifold when L is a sphere, aspherical exactly when L is a flag complex, and its fundamental group is the commutator subgroup of the right-angled Coxeter group of L. Its homology is the sum of the homology of all induced parts of L. In every dimension from four on, filling homology spheres gives closed aspherical manifolds not covered by Euclidean space.
- gives: Everything in halfway_rule except the machine. It says nothing on how few coordinates a given manifold needs when tracks may be longer.
- for: M
- where: research/universal/manifold_bars.md

### state_complexes
- cite: Ghrist and Peterson, The geometry and topology of reconfiguration, https://www2.math.upenn.edu/%7Eghrist/preprints/statecpx.pdf
- says: Systems with local moves have nonpositively curved cube complexes that embed in the complex of a right-angled Artin group. Example 5.2 builds closed manifolds from flag spheres. Every finite nonpositively curved subcomplex of a product of graphs occurs (Theorem 5.11).
- gives: The same manifolds as halfway_rule, with two-way switches in place of bars. Which spaces occur is asked in Question 6.5. The number of coordinates is not treated.
- for: M
- where: research/universal/manifold_bars.md; research/universal/guide_limit.md
~~~

## (e) Line for the topic table of research/README.md

Suggested place: after the row for the sharp torus bound (`universal/guide_limit.md`).

~~~
| Can straight bars have a closed surface or a hyperbolic manifold as their space of positions? | [Five bars for every genus](universal/manifold_bars.md) · [Machines and homology](../lab/manifold_bars.py) · [Checker](../lab/test_manifold_bars.py) |
~~~

## (f) Rows for research/open_questions.md

~~~
| [Closed surfaces without orientation from straight bars](universal/manifold_bars.md) | Four bars give only tori. Five give every orientable genus from two on. The projective plane, the Klein bottle and Euler characteristic −1 are impossible. Complete searches with five bars of at most 4, 4, 3, 3, 3 positions found only orientable surfaces. | (M bound) Decide whether the surface of Euler characteristic −2 without orientation occurs. First look for a four-bar surface with boundary that contains a one-sided loop and double it with a fifth bar. |
| [Fewest straight bars for a hyperbolic three-manifold](universal/manifold_bars.md) | Six bars give only the three-torus. Twelve bars on the faces of a dodecahedron work. | (M bound) Look for eleven bars or fewer with longer tracks. In the genus construction a fifth bar doubles a surface with boundary. Find a three-dimensional piece with boundary on six bars that a seventh bar can double in the same way, so that the result contains no torus. |
| [Travel for genus g with five bars](universal/manifold_bars.md) | One bar with 2g − 1 positions and four with three suffice. Two bars with 4k + 1 and 4l + 1 positions give genus 1 + 4kl. Three positions each give genus 2, 3 and 5 only. | (bound) Find how the largest genus of five bars with m positions each grows with m. The construction gives order m². |
~~~

No statement of `research/universal/guide_limit.md` is replaced. That note bounds commuting loops inside any space, the new one bounds cohomology and closed manifolds. A pointer at its end is useful:

> [Half as many dimensions as bars](manifold_bars.md) shows by duality that N straight bars have no cohomology above degree N/2, and that with 2m bars every class in degree m comes from products of m flat rings.

## (g) Entry for index/dead_ends.md

~~~
### manifold_with_2d_bars
- tried: Realize a closed hyperbolic surface or manifold of dimension d with 2d straight bars, using longer tracks.
- why: With 2d bars the homology in degree d is spanned by products of d flat rings, so the only closed d-manifold is that torus.
- where: research/universal/manifold_bars.md
- instead: 2d+1 bars. Five bars give every orientable surface of genus at least two.
- for: M limit

### davis_space_itself
- tried: Take a homology sphere for the halfway rule to get a closed manifold not covered by Euclidean space as the pose space itself.
- why: The pose space has cone points that are not manifold points. Only its homotopy type is that of the manifold.
- where: research/universal/manifold_bars.md
- instead: Use a true sphere for a manifold, and state the other case up to homotopy.
- for: M
~~~

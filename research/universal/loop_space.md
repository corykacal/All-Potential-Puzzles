# One fixed 3D puzzle with an undecidable test on loops of solutions

A solution is a continuous motion from start to finish under travel limits. Imagine gently changing the whole motion until it returns to the original solution. This makes a **loop of solutions**. Can we shrink that loop to a single solution while keeping every intermediate motion legal?

There is a fixed ideal three-dimensional apparatus in which **any two solutions can be deformed into one another**, yet no algorithm decides this loop question on all inputs. The housing, piece, endpoints, travel readings and limits stay fixed. Only the finite description of the loop changes. A trivial winning motion is known in advance.

This is about higher-order motion planning. It gives no hardness result for finding one path, comparing a pair of paths, or solving a fixed challenge with a finite list of possible inputs.

## A realization with nineteen readings

The [flag orders](universal_layers.md) now give **eleven** readings for all presentations here, with alternatives at thirteen and fifteen that improve precision. For $r$ grade coordinates the marked compiler can use $11+r$ readings. The following earlier scales remain reproducible. With a different cell structure [nine readings](group_axes.md) now suffice for a presentation. [A fixed panel](universal_panel.md) can accommodate arbitrary diagrams as marked subgroups.

The [grouped construction](universal_axes.md#what-six-fewer-readings-cost) reduces this upper bound to **thirteen** while retaining the generators, relations, stage labels and loops below. It trades away meter precision. The [four-order option](universal_axes.md#seventeen-readings-with-linear-denominators) uses seventeen with linear denominators and improves both cost and precision over the original on the commutator. The default compiler keeps the nineteen-reading version.

Take any finite group presentation with $g$ generators, $l$ nonempty defining words and $s$ total letter occurrences in those words. The group itself can be infinite. There is a rational polyhedral housing with a point or a fixed-orientation translating solid, with
$$
N=1+11g+l+156s
$$
stages and **at most 19 fixed travel readings**. Its space of successful timed motions is path connected and has the prescribed fundamental group. Each generator has an explicit marked loop using twelve legs. The upper limits can all vary within positive error bounds.

Use the [stable travel model](../spaces/stable_diagrams.md). Paths have domain $[0,1]$, fixed endpoints and uniform distance. Reversal, waiting and boundary contact are allowed. The costs are total variation of $x$ and fixed projections $y-3jz$. The positive-volume version translates the prescribed solid inside an expanded free region. All statements concern exact mathematical geometry.

## From letters to a finite complex

Make a bouquet of $g$ three-edge cycles at a vertex $o$. Each cycle uses two private vertices. Write negative letters by going backwards. For each nonempty defining word take the cyclic list
$$
w_0,w_1,\ldots,w_{L-1},\qquad L=3\cdot\text{word length},
$$
of vertices on the corresponding walk. With cyclic indices introduce private vertices $v_0,\ldots,v_{L-1}$ and a private hub $a$. Insert the following triangles per step.
$$
(w_i,w_{i+1},v_i),\quad(w_{i+1},v_i,v_{i+1}),\quad(v_i,v_{i+1},a).
$$

This is a triangulated disk attached along its boundary walk. Repeated edges on the outer boundary are intentional. No interior edge is collapsed or duplicated by that identification. The edges from $v_i$ to the outer boundary go to the distinct vertices $w_i,w_{i+1}$. All other new edges lie in the private ring or join it to its hub. Even backtracking in a relator is allowed. The union is a genuine finite simplicial complex. By [van Kampen and the presentation construction in Hatcher, Corollary 1.28](https://math.uchicago.edu/~farb/algtop2023/Hatcher.pdf#page=31) the marked fundamental group is precisely the prescribed one.

There are $V=1+2g+l+3s$ vertices, $E=3g+12s$ edges and $F=9s$ triangles. Apply [two subdivisions](../spaces/incidence_limits.md#why-two-subdivisions-help). One stage is required for each nonempty chain of original faces. Counting by largest face gives $V+3E+13F=N$. At most eighteen rows test nested supports, and the stable housing adds one horizontal reading. The geometric cell count is at most $76N$ by the bound $N(4+4p)$ for $p$ rows. That counts cells of the center region.

## An effective loop alphabet

An original edge $u,v$ with face $e$ becomes the path of stages
$$
[u],\ [u<e],\ [e],\ [v<e],\ [v].
$$
Write a leg from stage $i$ to stage $j$ by varying the canonical witness settings as $u_i=1-\tau$, $u_j=\tau$, others zero. The parameter $\tau$ runs from zero to one. The resulting function of the leg parameter and the motion time is continuous. On rational rectangles it is bilinear, including the cases of constant or affine functions. Split at the fixed integer heights and at the two rational saturation breakpoints of the settings. A rational rescaling of time concatenates any finite word. Inverses simply reverse the order and direction of the legs.

The affine realization identifies the subdivided loop with the generator walk. Its map to the space of successful trajectories is the canonical inclusion followed by the witness map from [the stable proof](../spaces/stable_diagrams.md#why-the-comparison-persists-on-open-intervals). Both are homotopy equivalences. The composite gives the claimed isomorphism based at the witness for $o$. A word therefore shrinks precisely when it equals the identity in the presented group. Allowing the base point to move during the contraction gives the same verdict since only the identity is conjugate to the identity.

**The input can even have clearance.** Let $\mu$ be the smallest travel margin from the [off-tie construction](../spaces/incidence_limits.md#the-physical-comparison), $H=4+2p$, and use the [interior witness](../spaces/stable_diagrams.md#keeping-the-witness-off-the-walls) with
$$
\epsilon=\frac{\mu}{8NH(4N+1)}.
$$
At each integer height the $x$ change is at most $\epsilon$ and the $y$ change at most $(4N+1)\epsilon$, since the saturation slope is $4N$. Height is unchanged. Each reading thus increases by at most $2NH(4N+1)\epsilon=\mu/4$. These paths avoid the walls at every intermediate time and still work when all limits move by less than $\mu/2$. Varying the perturbation continuously preserves the loop verdict. The endpoints are on the boundary and the contractions under consideration may use boundary contact.

## The undecidable question

Fix once and for all a finite presentation with undecidable word problem. This is the classical [Novikov–Boone theorem](https://www.repository.cam.ac.uk/bitstream/1810/246916/1/BridWiltInvent3.pdf#page=1). Fix its housing and the finite alphabet of marked loops just constructed. Any procedure deciding contractibility for all words of this alphabet would decide that word problem. The reduction also gives the explicit piecewise bilinear input if an algorithm takes the whole parameterized family instead of an alphabet word. Every input is a legal loop. The reduction needs unbounded input length, with no changes to the machine.

This argument concerns a fixed finite but potentially large device. It is an existence theorem. We have not implemented an explicit Novikov–Boone presentation as hardware. The [two-record obstruction](../background/complexity.md#two-independent-cancellation-records) in this repository instead evaluates free cancellation records while choosing a winning play. Here the obstruction is in the actual topology of all affordable continuous motions with no external word checker.

[Ordinary fit under geometric errors](../spaces/stable_audit.md#decoding-without-trusting-the-walls) preserves this test by a retraction even when the perturbed housing introduces additional features. The hypotheses and bounds on both solids are essential.

## Programming changes in the group

Over finitely many tuple grades with $r$ coordinates, take a commuting diagram of finitely presented groups and explicit homomorphisms specified by generator images. Make separate copies of all the generators and relations of each object. Give each its object's birth grade. For each cover $g<h$ and source generator $x$, add a relator
$$
x_g f_{gh}(x)_h^{-1}
$$
at grade $h$. Its word means the inverse of the whole supplied image word after the single source generator. The construction assumes the specification consists of valid maps that commute in the given groups. It does not decide that condition in general.

At query $b$, every earlier generator is identified with its image at $b$ by following covers. The maps to the group at $b$ satisfy every relator by commutativity. The inclusion of the copy at $b$ is their inverse. These comparisons commute under all increases and use the same marked base trial. Grading each new disk at its defining word's grade gives a filtered complex. Give each chain stage the birth of its largest face and use [one further row per grade coordinate](../spaces/incidence_limits.md#the-graded-construction). At most $19+r$ readings suffice. Neither the number of objects nor the size of their groups occurs in this bound.

The grouped improvement also works before appending the grade rows, giving at most $13+r$ readings. [Four fixed settings](../spaces/diagram_cost.md#four-settings-and-one-input-word) already make the minimum adjustable count undecidable if the group maps are the required observation.

## Reproduction and limits

~~~text
python -B lab/loop_space.py 2 --relation 1 2 -1 -2 --word 1 2 -1 -2
python -B lab/test_loop_space.py
~~~

The [compiler](../../lab/loop_space.py) makes the two generators commute by filling the indicated loop. It produces 648 stages, 19 readings, strict travel tolerance $1/436$ and 48 legs for the test word. Without the relation the same commutator is a reduced nonempty word in a free group. The exponent sums and first homology agree in both examples. The loop verdict changes.

The [checks](../../lab/test_loop_space.py) compute homology directly from oriented triangles in several characteristics, verify the marked subdivision paths and sample bills, and use a finite permutation quotient to detect a nontrivial commutator. The graded example first adds a generator then identifies it with an earlier one. A small motion witness is checked by clipping each segment against the actual convex cells.

[Ziemiański](https://arxiv.org/pdf/1502.04498#page=10) already realizes finite homotopy types in components of execution spaces. The specific synthesis here is a connected full space of timed translations in three dimensions with a fixed number of stable travel readings, a linear stage bound and an explicit alphabet. The proof uses established results on group presentations and undecidability. No priority claim, Lean proof of the reduction or hardware test is made.

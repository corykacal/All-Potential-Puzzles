# Six pegs and three ways to change a winding

Wind one cord around six retractable pegs. Can you change its pattern while leaving at least one peg in place? Can you change **which** peg survives by gradually adjusting your whole solution?

Three patterns give three missions. Each admits **960 orders**, needs **1,500 mm of total peg travel** and requires **850.56 mm of peak cord payout** to two decimal places in the proposed geometry. Their solutions form one, two or three groups that cannot be joined by continuously changing an optimal play.

[Hand challenge](#hand-challenge) · [Six-peg atlas](#six-peg-atlas) · [Geometry](#geometry-and-travel) · [Continuous proof](#proof-for-continuous-motions) · [Shared peg theorem](#shared-peg-theorem) · [Timing twins](#timing-twins) · [Checks](#checks-and-limits)

## Hand challenge

Start with five pegs a, b, c, d, e. Read a pattern from bottom to top. Lowercase means one loop around that peg and uppercase means the same trip backward.

| Challenge | Initial pattern | Target |
|---|---|---|
| Short | `cabCdAeDBE` | Straight |
| Long | `cdeabDECBAedED` | Straight |

1. Choose an order in which to pull out the pegs. Pause once with at least one still standing. This checkpoint is the gate G.
2. By G, reshape the strand to the target with both ends staying at their eyelets. Never pass through a standing peg. After G hold the target and pull out the rest.
3. Try leaving **a and e** at G. Next try leaving **c, d and e**, then each pair of those three. One pattern traps the cord on three pegs even though any two of them let it go.

For a paper trial cross out both cases of every removed letter. Cancel adjacent opposite cases of the same letter until no more cancel. Reaching the straight target is possible precisely when nothing remains. For two wound patterns, reduce both using the same surviving pegs and test equality. No erasing at opposite ends. The eyelets fix the starting point.

**Answer.** Pull c, b, d, pause at G, then pull a, e. Short gives `aAeE`, which clears. Long gives `eaEAeE`, which reduces to `eaEA` and blocks the transfer. On c, d, e alone, Long gives `cdeDECedED`. It stays wound, but deleting any one label in both cases frees it. The [timing comparison](#timing-twins) explains why observations of just one peg fail.

## Six-peg atlas

Use a through f and three target patterns. Start at any one with all pegs seated. Choose a different target. For a fresh mission reset by reinserting every peg while holding the target still. Both wound patterns leave all peg columns clear.

| Station | Pattern |
|---|---|
| 1 | Straight |
| 2 | `caefCdAbFDEB` |
| 3 | `bacfBDeCAdEF` |

**Challenge.** Find a transfer from 2 to 3 with exactly two pegs still in place at G. Try to change it to a transfer leaving just b by a series of adjacent swaps of peg withdrawals and G, staying legal after each swap.

**Solution and complete rules by pair.** Every singleton survives. The table lists every allowed pair. Three or more survivors always block the mission.

| Transfer | Allowed pairs | Swap group sizes | Space of minimum-travel motions up to homotopy |
|---|---|---|---|
| 1 to 2 | ab, bc, cd, de, ef | 960 | A point |
| 1 to 3 | ac, bd, be, df, ef | 288, 672 | A point and a separate circle |
| 2 to 3 | ae, af, ce, cf, ef | 120, 120, 720 | Two circles meeting at a point and two separate points |

For instance pull b, c, d, f, pass G, then pull a, e. On a and e both patterns reduce to `aeAE`. Reaching the lone survivor b by swaps is impossible. It has no partner, so cannot briefly share G with another survivor as the order changes. On a, e, f all three pairs work as pair tests, yet the two full projections `aefAFE` and `afeAEF` differ. The triangular circuit has no filling.

Each nonempty survivor set $S$ contributes $(n-|S|)!\,|S|!$ strict orders on $n$ pegs. Here six singletons contribute $6\cdot120$ and five pairs $5\cdot48$. For fixed $S$, adjacent swaps freely sort either side. Swapping G across a peg adds or deletes a survivor if the new set works. This proves the component counts. The continuous statement below includes simultaneous withdrawals and cord changes.

These are the three homotopy types of the [switch atlas example](../spaces/face_atlas.md), realized here in a different medium. A complex with two independent one-dimensional cycles in one component needs at least four vertices in that component. Two more components require at least two other vertices. Thus **six pegs are necessary** for the third type in this model. With station 1 straight, the listed survivor sets also force both wound patterns to have at least 12 letters. Each peg has zero net winding since every singleton works, and it must occur because each peg has an incompatible partner. Both bounds are attained.

## Geometry and travel

Use a rectangular chamber with height $0\le z\le H$. A cord centerline is the graph $(p(z),z)$ of a continuous planar path with $p(0)=p(H)=o$. Different heights may pass over the same point in plan. The graph condition prevents self-crossings in space. The eyelets fix the endpoint positions and allow material to enter or leave through a take-up reel. The deployed length is bounded above. A fixed-length embedded knot has different constraints.

The peg footprints are disjoint grid squares strictly inside the rectangle. A full peg excludes its open square at every height. The boundary of that square is allowed for the modeled centerline. Enlarge squares over the real shaft dimensions to reserve clearance. Each tip has an independently controlled continuous height $h_i(t)$, from $H+D$ at time 0 to $-D$ at time 2. Forbid the open footprint up to height $h_i(t)+\delta$, with $0\le\delta<D$. The top and bottom guides prevent going around an endpoint of a full peg.

At the checkpoint $t=1$ require **some** $h_i(1)>H$. The target cord must be reached by time 1 and held until time 2. A surviving peg is one strictly above that line. In strict orders record each peg passing the line and the checkpoint. Ties and pauses belong to the continuous model. The checkpoint is a play rule. Time labels order actions and impose no speed limit.

Minimize the sum of total variations of the $h_i$. The lower bound $n(H+2D)$ is attained exactly when every tip is nonincreasing. The cost does not charge cord manipulation. Permit an optional common upper bound on the horizontal Lipschitz constant of $p$ as a function of height. Both endpoint patterns must meet it.

### A concrete layout

Take $H=240$, $D=5$, $\delta=0.5$ in mm. Use a horizontal rectangle $[-36,36]\times[-5,20]$, eyelets at $o=(0,0)$, and pegs centered at $(x_i,10)$ with $x_i=5(2i+1-n)$ for $i$ starting at zero in alphabetical order. Exclude a square of side 4 around each center. A nominal square shaft of side 3 would leave 0.5 mm lateral reserve for the centerline.

For a positive letter go from $o$ to $(x_i,0)$ and up the page to $(x_i,7)$. Trace the counterclockwise boundary of a square of side 6 centered on its peg, returning to the starting midpoint. Retrace the stem to $o$. Reverse the entire lobe for a negative letter. These give the usual free generators. A ray from each peg to the top edge of the plan crosses only its own lobe once.

The planar length of a lobe is $38+2|x_i|$. Allocate height in proportion to planar arclength along the whole pattern. With total planar run $A$ its deployed length is $\sqrt{H^2+A^2}$ and its horizontal slope is $A/H$. The straight pattern has $A=0$. Both six-peg patterns have $A=816$, hence the opening figures. The five-peg patterns have $A=620$ and $892$, respectively. A slope cap of 4 suffices throughout all examples.

For a hand model mark the letter heights beside the frame and wind progressively up the pegs, keeping the returns above the outward passages. Pull the unwanted pegs completely below the deck before manipulating the strand. Loops around missing pegs can shrink along their stems. Two consecutive opposite lobes can retreat together along the same planar route at different heights. For exact length control the proof below gives a continuous ideal motion.

## Proof for continuous motions

Let $u,v$ be endpoint words. Write $\rho_S$ for deletion of letters outside $S$ followed by free reduction. Define the simplicial complex

$$
L_{uv}=\{S:\rho_S(u)=\rho_S(v)\}.
$$

Deleting more letters preserves equality. If this complex contains a nonempty face, the space of **all** minimum-peg-travel motions has homotopy type $|L_{uv}|$. Every strict order with an allowed nonempty suffix is attainable. These conclusions hold for any payout cap at least the longer endpoint length and any common slope cap met by both endpoints. In particular the minimum possible peak payout is exactly the larger endpoint length. If no singleton works, no motion attains the monotone travel bound.

### Holding a fixed set of pegs

With pegs $S$ fully present, the planar domain $X_S$ is the rectangle with their open squares removed. Its fundamental group based at $o$ is free on their lobes, by cutting from holes to the outer boundary. Filling a hole deletes its generator. A continuous motion gives a based homotopy of its traces, so projected words must agree. This obstruction applies even if a real cord strays from height order while staying inside the full-height barriers.

For sufficiency give $X_S$ its intrinsic length metric. Its grid of squares has vertex links that are paths or four-cycles. They are flag, so the universal cover is CAT(0) by [Gromov's link condition and Cartan–Hadamard, Schwer, Theorems 2.17 and 1.11](https://www.uni-muenster.de/AGKramer/SeminarSS15/CubeCplx-Lecturenotes.pdf#page=13). Thus there are unique geodesics varying continuously with their endpoints, and distances under proportional geodesic interpolation are convex. The inequality follows from triangle comparison for two segments sharing an endpoint, then inserting the segment joining the first start to the second finish.

Lift the two traces from the same lift of $o$. They end at the same lifted point exactly when the projected words agree. At each height interpolate along the unique geodesic between the lifts. Project back. If $d_0,d_1$ are the original lifted distances between samples at heights separated by $h$, the intermediate distance at proportion $\lambda$ satisfies $d_\lambda\le(1-\lambda)d_0+\lambda d_1$. This preserves the slope cap since intrinsic distance between samples is at most the length traced between them. For total length use

$$
\sqrt{h^2+d_\lambda^2}\ \le\
(1-\lambda)\sqrt{h^2+d_0^2}+\lambda\sqrt{h^2+d_1^2}.
$$

Sum over a height partition and take the supremum. Intrinsic and ambient arc lengths of each graph agree, since intrinsic distances dominate ambient distances and are bounded by corresponding subarc lengths. Lifting preserves lengths locally. This proves the payout bound even for a wound target. It coexists with minimum peg travel by releasing all unwanted shafts first and holding the survivors until after G.

The same interpolation contracts the space of strand motions between the two fixed patterns. Interpolate each motion pointwise to the canonical motion just constructed. Every time slice lifts from the fixed basepoint, the boundary data agree, and the inequalities still apply. Continuous variation of the lifts follows from covering-space lifting on compact parameter intervals. The argument uses fixed obstacles in this step. [Chambers et al.](https://jeffe.cs.illinois.edu/pubs/pdf/frechet.pdf#page=5) likewise use universal covers to study obstacle-respecting deformations of curves.

### Letting all pegs move

Use uniform convergence on the tip motions and on the full map $(t,z)\mapsto p_t(z)$. The optimal motion space is metrizable. Cover it by the open sets $U_i$ where $h_i(1)>H$. In the intersection for $S$, those pegs stay full until the checkpoint by monotonicity. Therefore every intersection with incompatible $S$ is empty.

For compatible $S$ the following deformations work on the entire intersection.

1. Delay the strand until time $1/3$, rescaling its old first unit of motion into $[1/3,1]$. Vary the delay continuously from zero. Every pose is now used at a time with weakly shorter pegs, hence remains safe.
2. Linearly interpolate tip histories to fixed ones. Retract all pegs outside $S$ completely during $[0,1/3]$. Keep the others high through 1 and retract them during $[1,2]$. In the first interval the starting pattern avoids every peg. In the middle interval no outside tip can get longer in the interpolation, and the strand already avoids all of $S$. At the end the fixed target avoids all pegs. Monotonicity and the strict checkpoint test for $S$ persist.
3. Contract the remaining strand histories by the fixed-domain argument.

Thus every nonempty finite intersection is contractible. Its incidence pattern is exactly $L_{uv}$. The [open-cover nerve theorem, Bauer, Kerber, Roll and Rolle, Theorem D](https://arxiv.org/pdf/2203.03571#page=10) gives the claimed homotopy equivalence. Without the strict condition of a surviving peg, releasing all pegs before moving the strand gives a common contraction.

## Shared peg theorem

Which labeled survivor complexes can be specified for **all** pairs of stations on one common peg set? For each $S$ declare stations $i,j$ equivalent when $S\in L_{ij}$. Give every diagonal pair the full simplex. Besides downward closure and the empty face, the exact condition is that each such relation is an equivalence relation.

Necessity follows from equality of projected words. For sufficiency, for every nonempty $S$ build a word $B_S$ on just $S$ that is nontrivial and becomes trivial upon deleting any one label. Start with a single positive letter for a singleton. For a larger set split it in two, construct words $x,y$ recursively and take $xyx^{-1}y^{-1}$. The alphabets are disjoint, preventing cancellation between blocks. Deleting a label kills one whole child.

Number the classes at each $S$ separately, starting at zero, and write $c_S(i)$ for the number assigned to station $i$. Use the same fixed subset order for every station and lace

$$
w_i=\prod_{S\ne\varnothing} B_S^{c_S(i)} .
$$

Projection to $T$ erases every block except those indexed by subsets of $T$. Equivalent stations at $T$ agree on every such block by downward closure. If they differ, take an inclusion-minimal distinguishing $S\subseteq T$. Project to $S$. All surviving factors agree except the power of $B_S$. Distinct powers differ since a nontrivial free-group element has infinite order. Hence the original projections at $T$ differed too.

This construction can be large. It gives a test for sharing labels and also permits independent pairwise homotopy targets as in [the face atlas](../spaces/face_atlas.md). Give each pair its own disjoint peg labels and make its allowed nonempty sets exactly its chosen faces on those labels. A nonempty subset then relates at most one pair of different stations. For one fixed straight-to-wound mission, a shorter construction concatenates $B_F$ over **minimal forbidden sets** only. A forbidden $F$ can detect itself by projection since no other minimal forbidden set is contained in it.

## Timing twins

For each peg separately, count the legal strict orders with that peg and G in each pair of slots. Count orders uniformly, without linking individual plays between histograms. The five-peg patterns in the hand challenge have the following survivor graphs. No larger set works.

| Pattern | Legal pairs | Orders | Swap group sizes |
|---|---|---:|---|
| Short | ae, ce, cd, bd | 168 | 168 |
| Long | ab, cd, ce, de | 168 | 60, 108 |

The path and the disjoint edge plus hollow triangle have matching degrees at every label. They reproduce the small [gate trade](../spaces/face_trade.md) with the survivor side of G reversed. The continuous motion spaces are a point versus a circle and a separate point.

A second pair attains the same distinction with **12 turns on each cord**. Use a straight target on six pegs. Pattern `cadbCeAfBEDF` accepts the path af, cf, ce, de, bd. Pattern `cdabCDefBAEF` accepts ab, ce, cf, de, df. Each singleton works, and these are all the larger faces. Each has 960 orders and the same one-peg timing histograms. Their group sizes are 960 versus 288 and 672. Both have the same geometric payout in the layout above.

### Sharp turn budget

For two straight-target patterns with matching one-peg timing and different homotopy types of minimum-travel motions, **at least 24 signed letters in total** and **at least 12 on the longer pattern** are necessary. The examples attain both bounds. The unit is one generator lobe in the chosen basis.

**Proof.** As in [gate timing](../spaces/face_trade.md), the observations recover for every size $s$ the number of survivor faces of that size containing each label. Sum orders with $s$ survivors and the label after G and divide by $s!(n-s)!$. These counts conversely reconstruct the histogram because positions on each side are interchangeable. Size totals follow by summing over labels and dividing by $s$.

Ignore labels with no legal singleton when comparing the two complexes. Their sets agree between boards. A surviving label absent from its word makes that complex a cone, as adding the label never hurts. A cone point is detected by belonging to half the faces including the empty face in the total. Deletion injects faces containing the point into those omitting it, and equality makes this a bijection. Both complexes would then be contractible. Consequently each of the $p$ surviving labels must occur at least twice in each pattern, since its net exponent is zero.

At most four surviving labels cannot suffice. The [small-case timing argument](../spaces/face_trade.md) gives isomorphism, also checked directly below. For $p\ge6$ the lower bound is already $4p\ge24$ total. At $p=5$, two flag complexes, those determined by their allowed pairs, cannot suffice either. The finite check below establishes this last fact.

A nonflag complex has a minimal forbidden set of size $r\ge3$. Restriction to that set is a nontrivial Brunnian word, killed by every proper deletion. Its length is at least $2r+4$. To see this directly, cyclically reduce it. Every letter type still occurs, with zero exponent. If all occur at least four times the bound follows. Otherwise rotate to $xUx^{-1}V$ where neither interior word contains x. Deleting x forces $V=U^{-1}$ as reduced words. Deleting any other label must make $U$ trivial, since a surviving nonempty reduced $U$ cannot commute with the separate letter x. Thus $U$ uses every other label and each at least twice, as $r-1\ge2$. The total is at least $2+4(r-1)\ge2r+4$. A nonflag pattern therefore needs at least $2p+4=14$ turns at five surviving labels. Its partner still needs ten. This proves both bounds.

For stronger observations, matching the joint positions of G and any $k$ labels forces agreement on every face of size at most $k$. If the complexes differ, each side excludes some set included by the other because the size totals agree. A minimal forbidden subset of that set has size $r\ge k+1$. The exact minimum Brunnian length from [Gartside and Greenwood, Theorem 7](https://www.impan.pl/shop/en/publication/transaction/download/product/88964#page=9) gives at least $2^m(2^m+3j)$ turns on those labels alone for $r=2^m+j$, $0\le j<2^m$. This gives a quadratic contribution to the turn budget.

## Checks and limits

Run `python -B lab/test_rope_station.py -v`. The [independent checker](../../lab/test_rope_station.py) reduces projected words, enumerates strict orders, walks the adjacent-swap graphs and compares labeled timing histograms. It checks the atlas construction for all 670 compatible equivalence families on three pegs and three stations among $5^7$ candidate assignments.

For the small-case lower bounds the checker enumerates faces by increasing size, branching only when every immediate deletion is already present. It groups complexes by sorted vectors of labeled face incidences by size. Within every group it checks identical canonical face encodings under all vertex permutations. With one through four active labels the counts of labeled complexes are 1, 2, 9 and 114, giving 1, 2, 5 and 20 timing classes. On five labels it closes every one of the 1,024 graphs under cliques, obtaining 34 classes. This proves the finite isomorphism claims. It does not test the continuum argument.

[Demaine and colleagues](https://erikdemaine.org/papers/PictureHanging_TOCS/) already realize arbitrary monotone removal predicates by rope words. [Gartside and Greenwood](https://www.impan.pl/shop/en/publication/transaction/download/product/88964) analyze minimal Brunnian words and their braid interpretation. The proposed additions here concern optimal continuous histories, compatibility across endpoint patterns and the cost of hiding a change of topology from timing observations.

**Physical falsification.** Verify that a full peg spans the chamber under load, the tip marks distinguish the checkpoint, and the stock and guides allow the longest pattern. Try the permitted two-peg transfer and the blocked three-peg one. A bypass with the rods still spanning would falsify the model or its setup. Test a full reset and check that material feeds through the eyelets. The proof assumes a centerline with no minimum bend radius, no self-contact restriction beyond height order, ideal control throughout the chamber and free payout up to its cap. Real hands, thickness, friction and sharp corners may obstruct the witnesses. As with [guided clearances](../universal/guided_robustness.md), enlarging an exclusion zone is a particular geometric assumption. No physical build, drop test or play trial has been performed.

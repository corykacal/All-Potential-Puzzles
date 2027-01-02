# Seven hidden boards with identical timing counts

Give a keeper six numbered switches and a gate G. Start with only G on and finish with exactly the six numbers on. Flip one switch at a time. The keeper rejects an empty setting. While G is off, any nonempty set of numbers works. While G is on, any set of at most two numbers works, ten selected triples work, and no larger set works.

A keeper secretly selects one of **seven boards** described below. Every board has 95 legal settings and 1,800 shortest words of seven flips. For every choice of two numbered switches, even a complete table of their exact slots together with the gate slot is identical across all seven boards. Yet the [space of monotone solutions](face_path_space.md) is contractible for six boards. The seventh has **two independent two-dimensional cycles** and two independent loops. This is the largest possible difference in the second Betti number over the field of two elements on six numbered switches with these timing observations.

## Pick a board

Divide the numbers into $A=\{1,2,3\}$ and $B=\{4,5,6\}$. A string like 124 names an unordered triple.

| Board | Triples allowed with G |
|---|---|
| H | 124 125 126 134 135 136 234 235 236 456 |
| L for the matching 1→4, 2→5, 3→6 | 123 124 125 134 136 156 235 236 246 345 |

H accepts the whole of B and every triple made of two members of A and one of B. To make any of the six L boards choose a bijection $f:A\to B$. Exchange 456 for 123. For each $x\in A$ remove $(A\setminus\{x\})\cup\{f(x)\}$ and add its three-element complement.

Each board has $63+1+6+15+10=95$ states. In a shortest play the first $s$ switches before G must form a nonempty allowed set. Its members can be raised in any order, and the remaining numbers in any order afterward. The number of such plays is

$$
6\cdot 1!5!+15\cdot 2!4!+10\cdot 3!3!=1800.
$$

For physical play, the keeper can use a concealed table and tell the player only whether the proposed third switch would engage. A mechanical version would need independent guides and a way to conceal which catch blocks an attempt. The [gate compiler](../../lab/face_gate.py) uses bar 7 for G. Supplying each missing triple together with G as a forbidden group suffices. Every quadruple contains a missing triple. On H, a quadruple either includes all of A or contains a forbidden one-A two-B triple. On L, only two of the three A pairs work with each fixed B label, each B pair works with just one A label, and 456 fails.

The [test program](../../lab/test_face_twin_census.py) exposes the inputs as `product_spec(board)` for each mask from `twins()`. Each compiles to 21 bars including hidden helpers and 25 selector plates. In the digital test every shortest word lifted to a motion program with the prescribed visible switch sequence. The experiments assume ideal guidance and unscored hidden movements. They do not establish printed fit, silence or operation by hand.

## Four questions identify the hidden board

A question names a triple and asks whether it can be raised while G remains on. Return to the start between tests. Count one binary answer each time. Give the player no indication which forbidden group blocked a move.

Ask about **156, 146, 256, 246**. All four answers are no on H. On an L board the first two answers test $f(1)=4$ and $f(1)=5$. Two negative answers imply $f(1)=6$. Likewise the last two answers identify $f(2)$, leaving a single choice for $f(3)$. Since a bijection cannot send both 1 and 2 to 6, exactly one board gives four negatives.

No adaptive strategy can guarantee success in fewer questions. The triples 123 and 456 split the seven boards one against six. Every other triple tests an equality $f(x)=y$ or its complement, splitting them two against five. Even the most favorable first question leaves a branch with at least five boards. Two more yes-or-no answers distinguish at most four. Thus **four preset questions are optimal even against adaptive play**.

## Why all seven match and why there are no others

As in [the timing theorem](face_trade.md#exactly-what-the-observations-recover), compare separate histograms over all shortest words. The observations retain the exact order within each tracked pair and the exact slot of G. They do not correlate different histograms by a common play ID. With all smaller layers fixed, these observations are equivalent to the fifteen pair counts $c_{ij}$, the number of accepted triples containing each pair. For example, put G fourth and require i and j to precede it. That event occurs $36c_{ij}$ times. Conversely the counts give the total number of triples and the number containing each single label. Inclusion–exclusion recovers any before/after assignment for a pair, and permutations of unobserved labels fill the free slots.

Here each pair inside A occurs three times, each pair inside B once, and each cross pair twice. To derive every board with these observations, let $t_i$ count the triples with i members of A. Then

$$
3t_3+t_2=9,\qquad 3t_0+t_1=3,\qquad \sum_i t_i=10.
$$

Hence $t_0+t_3=1$. If $t_0=1$ the table is H. Otherwise 123 occurs, three old two-A triples are omitted, and three new two-B triples appear. Relative to H the cross-pair counts are unchanged.

Each A pair loses exactly one old triple. Thus each A vertex loses two cross incidences and gains one new triple with two B vertices. Each B pair occurs in one new triple, so each B vertex gains two cross incidences and loses one old triple. If x gains the pair $B\setminus\{y\}$, neither of its two lost cross incidences can involve y. The unique old triple omitted at y must therefore use $A\setminus\{x\}$. This forces precisely the six matchings. The timing data identify A and B by their different internal pair counts.

## What changes in the solution space

Let L denote the simplicial complex of numbered subsets allowed with G on, irrespective of the board's name. The [monotone path theorem](face_path_space.md) identifies the homotopy type to test with $|L|$. A filled triangle represents a permitted triple. There are no tetrahedra in this census.

* **H.** Each vertex of B cones off the three-edge boundary of triangle 123. These three disks meet along that common boundary. The remaining filled triangle 456 meets this union only at its corners. Collapse that triangle onto two of its edges. The three disks by themselves have the homotopy type of two spheres joined at a point, as can be seen by contracting one of the disks. The two additional edges each join points in a connected space, adding one circle each up to homotopy. Thus $\beta_2=\beta_1=2$.
* **Every matching.** A B pair occurs in a unique filled triangle. Collapse each such triangle across its B edge. At each B vertex the remaining two triangles use two different A pairs. Each triangle now has a cross edge used nowhere else, so collapse both across such edges. Remove the remaining triangle 123 across a free edge. What remains is a connected graph with six vertices and $15-10=5$ edges, hence a tree. Thus $\beta_2=\beta_1=0$.

These arguments for the two examples apply over any field. The exhaustive maximum below uses $\mathbb F_2$. In the [full configuration space](face_trade.md) the homotopy type is suspended, so the difference detected in dimension two of the monotone solution space occurs in dimension three there.

## Exhaustive six-number census

Fix all 15 numbered pairs, no four-element sets, and any choice of the 20 triples. The $2^{20}=1,048,576$ labeled boards give **995,085** distinct timing profiles. The table counts profiles by their number of labeled boards.

| Boards per profile | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Profiles | 950,564 | 37,650 | 5,340 | 1,080 | 360 | 70 | 20 | 1 |

There are 65,286 unordered pairs of distinct boards with identical observations. Exactly **9,840** differ in $\beta_2$. Each such pair differs by replacing four triples with four others. A relabeling below permutes the six numbers **simultaneously on both boards**, keeping the gate fixed.

| Accepted triples on each | Difference in $\beta_2$ | Labeled pairs | Classes up to relabeling |
|---:|---:|---:|---:|
| 8 | 1 | 360 | 1 |
| 9 | 1 | 2,160 | 3 |
| 10 | 1 | 4,680 | 7 |
| 10 | 2 | 120 | 1 |
| 11 | 1 | 2,160 | 3 |
| 12 | 1 | 360 | 1 |

Consequently the [eight-triple example](face_trade.md#try-the-seven-switch-instance) is the unique smallest pair up to relabeling **by number of accepted triples**. The construction in this note is the unique maximum-gap pair up to relabeling. There are $\binom63=20$ choices of A and six possible partners for H at each choice. The table counts differences in a particular Betti number. Equal Betti numbers alone do not certify identical topology.

**Allowing all layers.** With six numbers the observation fixes every layer except triples. For sizes up to two observe the whole set before G. For sizes four and up observe the whole complement after G. Removing common higher faces changes $\beta_2$ on both boards by the same rank of the boundary from tetrahedra. Restoring any missing common edges adds only zero rows to the triangle boundary matrix. Thus the same upper bound of two holds for every gate link on six numbers in this observation model. The extremal triples already use all pairs and preclude all tetrahedra, so this extension adds no other extremizers.

## How to reproduce and challenge the counts

Run the [independent checker](../../lab/test_face_twin_census.py) from the project root with Python 3.10 or newer. The quick check includes all seven timing laws, all 128 possible settings per board and a motion program per board. The full check also searches the entire population and lifts **12,600** shortest plays, comparing visible strokes with each intended word.

~~~powershell
py -3 -B lab/test_face_twin_census.py
py -3 -B lab/test_face_twin_census.py --full
~~~

**Partition without a million-entry index.** Let m be the total number of chosen triples, $d_i$ the number through i, and F any triple. The observation determines the number selected from the complementary pair $F,F^c$ by

$$
\mathbf 1_F+\mathbf 1_{F^c}
=m-\sum_{i\in F}d_i+\sum_{\{i,j\}\subset F}c_{ij}.
$$

Here the indicator means membership in the chosen triple list. A selected triple meeting F in r vertices contributes $1-r+\binom r2$, which is one for zero or three and zero otherwise. The ten complementary pairs therefore have fixed occupancies within an observation class. List which pairs have occupancy one. Try their orientations, grouping by the fifteen pair counts encoded as digits in base five, since no pair can occur more than four times. Add each common choice of occupancy zero or two on the remaining pairs. This visits every board exactly once. The largest orientation search has $2^{10}$ entries.

Compute $\beta_2$ by subtracting the mod-two rank of the triangle boundary columns from the triple count. For each pair with different ranks, place the higher nullity first. Apply every permutation of the six labels and verify that these full orbits account for exactly the observed pairs.

**Independent arithmetic check.** One can enumerate the matching *differences* instead. Each complementary pair contributes either zero difference or one of the two signed exchanges. Among $3^{10}$ assignments discard the zero assignment, require every pair-count difference to vanish, and identify simultaneous sign reversal. This gives 15 patterns exchanging four triples, 15 exchanging six, and six exchanging ten. For a pattern exchanging t triples, each of the other $20-2t$ triples can be common or absent. This independently gives $15\cdot2^{12}+15\cdot2^8+6=65,286$ pairs.

For a second rank check form all mod-two sums of the ten tetrahedral boundaries containing vertex 1. Each has one private triangle opposite 1. Together they span all closed triangle sets on six vertices, since cancelling every triangle opposite 1 leaves a cone in which every remaining triangle has a private opposite edge. Count the sums supported entirely on a proposed board. Their number is $2^{\beta_2}$. This calculation over all 65,286 pairs gave the same difference table.

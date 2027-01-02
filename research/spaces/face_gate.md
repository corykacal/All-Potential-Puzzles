# One ring or two? Identical move statistics, different solution strategies

Take six numbered switches and a gate G. Start with G alone on. Finish with all six numbers on and G off. Toggle one switch at a time and never leave everything off. While G is on you may have zero, one or two numbers on. For two, the numbers must be neighbors in one of the following arrangements. Once G is off any nonempty set of numbers is legal.

| Puzzle | Neighbors while G is on | Shortest solutions | Sizes of strategy groups |
|---|---|---:|---|
| One ring | 12, 23, 34, 45, 56, 61 | 1,008 | 1,008 |
| Two rings | 12, 23, 31, 45, 56, 64 | 1,008 | 504 and 504 |

A strategy group consists of orders linked by legal swaps of consecutive moves. For example start with **1, G, 2, 3, 4, 5, 6**. Can the first move gradually be changed to 4? With one ring, slide G one place later, exchange the first two numbers and slide G back. This changes the first number to a neighbor. Repeat through 2 and 3, reordering the unrestricted tail as needed. With two rings this task is impossible. By the [triangle test](face_swaps.md) the first number can change only along the listed edges. The two groups are permanent even under continuous deformations with monotone visible bars.

## What an observer sees

Both puzzles have 76 visible states. All 21 pairs of switches are legal. Every distance between common positions is the number of differing bits, and every permitted position lies on a shortest play. Each shortest play uses each switch exactly once.

* Each first number gives $5!=120$ orders with G second. There are $6\cdot120=720$ such orders.
* Each oriented neighboring pair gives $4!=24$ orders with G third. There are $12\cdot24=288$ such orders.

In both rings **the position of G and the position of any one named number have exactly the same joint distribution across the two puzzles**. Every vertex has degree two. For a fixed gate position the symmetries of each graph are transitive on the numbers, so each available numbered slot has the same frequency for any particular label. Even the two-way comparison of which of any two numbers came earlier splits 504 to 504. Rotations, reflections and exchanging the two small rings give an automorphism exchanging any two specified labels. Yet observing whether 3 and 4 occupy the first two places in either order distinguishes the designs immediately, with 48 plays versus zero.

The [independent check](../../lab/test_face_gate.py) compares the position of each label jointly with the whole sequence of gate readings, occupancies and numbers of legal moves. All agree. Even the graph of adjacent swaps has 432 vertices of degree four and 576 of degree five in each puzzle. The graphs differ in connectedness. These statistics count all shortest plays uniformly. They do not model the preferences of human players.

**Exhaustion within this family.** A permitted triple of numbers with G would allow the gate to appear fourth. Once this is ruled out, only a graph on six numbers remains to choose. A number of degree $d$ starts $120+24d$ solutions. Thus the individual observations force degree two. A simple 2-regular graph on six vertices is one six-cycle or two three-cycles. The full check scans all 32,768 graphs, finding 60 labeled single rings and 10 labeled double rings.

## One gate for any finite complex

Choose a finite simplicial complex $L$ with all $n\ge1$ numbered vertices. When G is on allow exactly the faces of $L$, including the empty face of numbers. The full complex is the union of the simplex on the numbers and the cone $G*L$, glued along $L$. Every pair remains legal. The full configuration space has the homotopy type of the suspension of $|L|$, since the two pieces are contractible and the gluing is along a subcomplex. The [space of monotone plays](face_path_space.md) has the homotopy type of $|L|$ itself. In its equal-weight slice half the weight belongs to G and the rest is any point of $|L|$ scaled by one half.

This last identification also follows from [Ziemiański, Proposition 5.3](https://arxiv.org/pdf/1502.04498#page=9). General directed-path universality has precedents. The comparison here fixes the pairwise permissions, every common-state distance and detailed observations of solutions while changing the topology. For the two ring designs the whole configuration spaces have mod-two Betti numbers $(1,0,1)$ and $(1,1,2)$ respectively, with all higher entries zero. Their filled cubical cell counts agree in every dimension.

A shortest order is specified by a nonempty face $S$ activated before G, an order of $S$ and an order of its complement. Hence the number of shortest solutions is

$$
\sum_{\varnothing\ne S\in L}|S|!\,(n-|S|)!.
$$

This formula reads only the numbers of faces of each size. It forgets their attachment. Any partition of the numbers into cycles of length at least three gives the same individual position statistics at fixed $n$, with one strategy group per cycle.

The [sharp timing theorem](face_trade.md) extends the comparison to any number of observed switches. It also gives the minimum visible control count for identical observations and distinct topology.

## Reproduce the pair

~~~console
python -B lab/test_face_gate.py --full
python -B lab/face_gate.py --cycles 6 --mode layout
python -B lab/face_gate.py --cycles 3 3 --mode moves
~~~

The [generator](../../lab/face_gate.py) assigns G the highest number, seven for these examples. Its default output lists the forbidden groups and one common shortest play. With the [guided plate compiler](face_lift.md), the single ring needs 11 bars and 14 plates and the double ring needs 13 bars and 18 plates in these particular layouts. Their demonstration lists have 34 and 44 motions including helpers. The equality applies to visible flips. Physical observers can see differences in the hidden parts and no prototype test has been made.

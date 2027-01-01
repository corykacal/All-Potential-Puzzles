# When the dimension exceeds the rank

A fixed set of scalar limits has to distinguish many settings at once. In the [binary flat model](flat_orders.md#the-binary-order-theorem), write $\delta(E)$ for the order dimension of the flats of a nonempty simple binary configuration $E$ of rank $d$. Its **excess** is $\delta(E)-d$. The zero case has an older lattice-theoretic motivation. Positive excess can accumulate even when the chosen obstructions occupy only part of the menu.

## Historical boundary

* In 1961 Kirby Baker proved [additivity on bounded products, Property 3](https://www.math.ucla.edu/~baker/res/po/undergraduate_thesis.pdf#page=10) and [breadth at most order dimension, Property 6](https://www.math.ucla.edu/~baker/res/po/undergraduate_thesis.pdf#page=18). Immediately after Property 6 he proposed studying the difference structurally. For flats, breadth equals rank. The singleton flats of a basis are join-independent. Conversely, successively joining members of a join-independent family strictly raises rank at every step. Thus the [outerplanarity criterion](flat_orders.md#outerplanarity) characterizes the zero case of Baker's difference on finite binary geometric lattices.
* [Ganter, Nevermann, Reuter and Stahl (1987)](https://doi.org/10.1007/BF00340776) explicitly study order dimension for partition lattices and linear lattices over the two-element field. These are the flat lattices obtained from complete graphs and entire binary projective spaces respectively. Their published abstract reports quantitative bounds. The [TU Darmstadt preprint list](https://www.mathematik.tu-darmstadt.de/research/preprint_series/1986_1990/1986_1990.de.jsp) identifies an earlier version as number 968, February 1986, with the title *How small can a Lattice of Dimension n be?* The [publisher's abstract](https://link.springer.com/article/10.1007/BF00340776) gives no general equality characterization. The full text was unavailable in this search. Check both versions for equivalent intermediate results before claiming priority.
* [Sysło (1979), p. 49](https://www.sciencedirect.com/science/article/pii/0012365X79900608/pdf#page=3) gives the close graph precedent. A biconnected graph is outerplanar exactly when some cycle basis has acyclic intersection graph and any two basis cycles share at most one edge. He also gives a dual graph criterion by deleting one vertex. In [our recognition procedure](flat_orders.md#polynomial-recognition-from-binary-columns), terminal graphic circuits are chordless cycles. The shared-element forest check has precisely this old graph interpretation. The additional work is to recover the witnesses from binary columns and connect them to dimension.
* [Felsner and Trotter, Definition 3.1 and Theorem 3.2](https://trotter.math.gatech.edu/papers/118.pdf#page=5) already characterize outerplanarity by a refined dimension condition. Their orders are on **vertices** and separate vertices from nonincident edges, with a reversal constraint. Here orders are on **edges** and separate edges from closed edge sets. The number of orders at equality grows with rank.
* [Reiner and Welker](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/ReinerVictor/Reiner26.pdf#page=1) bound lattice dimension from homology of the order complex after the top and bottom are removed. For rank $d$ this complex has dimension $d-2$, so this particular obstruction can certify at most $d$. The puzzle application instead compares kernels of maps between different successful motion spaces.

I found no direct statement of the binary equality criterion in the sources checked under order dimension, breadth, geometric and bond lattices, Ferrers dimension, or outerplanarity. This search leaves historical priority open. [Poliakova's question about exceeding rank](https://arxiv.org/abs/2608.14092) concerns the poset of regions in a hyperplane arrangement. Our order compares closed sets of binary columns. A similarity in the titles does not establish overlap.

## Packing excess into the homology lower bound

If a restriction of $E$ consists of blocks $E_j$ whose spans form a direct sum, then
$$
\delta(E)-d\ \ge\ \sum_j \big(\delta(E_j)-\operatorname{rank}(E_j)\big).
$$
Extend the union of block bases to a basis of the whole configuration. Keep the blocks and each newly added basis element as a singleton block. This restriction has a product of flat lattices, so Baker's additivity applies. Its flats embed in the full lattice by taking closure in $E$, since intersecting back with the restriction recovers each flat.

Apply this to the [boundary columns on $n$ labels](flat_orders.md#stronger-lower-bound-without-named-trials) for any $2\le r\le n-2$. Put $d=\binom{n-1}{r-1}$. For $n>4$ we get
$$
\boxed{\displaystyle \delta(E)\ \ge\ d+
\left\lceil\frac{\binom{n-4}{r-2}}{n-4}\right\rceil.}
$$
For $n=4$ the one block below still gives $d+1$. In particular the middle layer at $n=8$ needs at least **37** adjustable readings under natural homology agreement, even without named trials.

**One block.** Use the basis of boundaries through label $0$, indexed by their other $r-1$ labels. A boundary omitting $0$ has as support all its $(r-1)$-subsets. Reserve three more labels $1,2,3$. Fix an $(r-2)$-set $A$ on the remaining labels. Take the three columns for $A\cup\{i,j\}$ with $1\le i<j\le3$, and all basis units appearing in them.

This is the cycle matroid of a subdivision of $K_4$. Draw a center with three spokes indexed by $A\cup\{i\}$. Join outer vertices $i,j$ by a path of length $r-1$. Use its $r-2$ private basis units indexed by $(A\setminus\{a\})\cup\{i,j\}$ for $a\in A$, plus the selected column for that pair. Removing the three selected edges gives a spanning tree. Each removed edge's tree path consists of its two spokes and precisely those private units. Thus the binary supports agree. The rank is $3r-3$ and the block has excess at least one.

In fact the excess is exactly one. Deleting one selected edge leaves two cycles glued along one spoke with trees attached, an outerplanar graph of unchanged rank. Append the removed column last in every witness order and add one order starting with that column. This restores all tests.

**Many blocks.** Two different choices of $A$ can share a basis unit only if they differ by a single exchange. Use the [Graham–Sloane residue construction, pp. 37–38](https://fanchunggraham.ucsd.edu/ron/papers/80_05_constant_weight.pdf#page=1). Number the remaining $n-4$ labels by distinct residues modulo $n-4$. Group the sets $A$ by their sum modulo $n-4$. A single exchange changes that sum, so every group uses disjoint coordinates. The largest group gives the bound. For $r=\lceil n/2\rceil$ the ratio $\binom{n-4}{r-2}/d$ tends to $1/8$, giving an additive gain of order at least $d/n$.

This lower bound concerns monotone settings and natural maps on reduced binary homology. It gives neither a matching physical construction nor a minimum for experiments that compare only homology dimensions. The [path bundle packing](flat_packing.md#more-independent-obstructions) improves some finite bounds, including 1,760 at fourteen labels.

# One cube shape can encode every finite diagram

Pick any finite, strictly commuting diagram of finite simplicial complexes and simplicial maps on a coordinatewise grade order. Assume at least one stage is nonempty. **A union of congruent, axis-aligned cubes in a single reversible gate reproduces it at the specified budgets.** The cubes are regions in control space. Their dimension grows with the input. This does not mean a kit of ordinary three-dimensional cubes can implement every puzzle.

This gives a two-way result for a specific physical model. All finite diagrams have a realization with this one shape of opening. Every such opening in the [gate model](../gates/gate_roundtrip.md#which-mechanisms-the-theorem-covers) has a finite description by intersection faces and prices. For a finite list of budgets its diagram can therefore be realized again with the cube construction, up to the stated equivalence after indexing the readings by their ranks. The [box conversion](../gates/gate_roundtrip.md#one-handle-per-box-intersection) even preserves the original readings over a continuous window when converting cubes to handles.

## Try the two-budget puzzle

The input has four solution components. With both budgets at 8, keep them distinct. Setting just the first budget to 10 merges opposite pairs. Setting just the second to 10 merges neighbors. Setting both to 10 combines all four.

~~~console
python -B lab/cube_diagram.py --example square | python -B lab/box_gate.py --stdin --budget 8 8 --budget 10 8 --budget 8 10 --budget 10 10
python -B lab/fork_gap.py --show input | python -B lab/cube_diagram.py --stdin
python -B lab/test_cube_diagram.py
~~~

The first command generates nine cubes in eleven control dimensions with two meters. Reading the nonempty intersections back gives 4, 10, 10 and 33 faces respectively. These are face counts, including vertices. The solution component counts are 4, 2, 2 and 1. A face records exactly which cubes admit a common affordable setting.

## The construction and its margins

Use the [finite diagram construction](filtration.md#the-finite-diagram-theorem) to obtain $n$ nodes, one per nonempty face at each grade. Each node $v$ has an integer grade $g(v)$ with $d$ coordinates. Join nodes when they are comparable in the constructed order. Cliques are exactly chains. Let $M_j$ be the greatest supplied grade on axis $j$, and let $s=4(1+\max_j M_j)$.

Use $n+d$ sliders with range $[0,3s]$. Give each node one cube of side $s$, specified by its lower corner. Inside the gate a player must stay in the union of the cubes. Entering one and leaving through another is allowed.

* On coordinate $j$ among the first $d$, set the lower endpoint of cube $v$ to $g_j(v)+1/2$.
* On the extra coordinate belonging to node $k$, use $3s/2$ for $k$ itself, $3s/4$ for neighbors of $k$ and zero for every other node.

Nonneighbors are separated by at least $s/2$ on one of their own coordinates. For a clique, the spread of lower endpoints in each extra coordinate is at most $3s/4$. If the owner belongs to the clique, all other members are neighbors. Otherwise only the lower two choices occur. The grade coordinates have spread less than $s/4$. Thus every clique shares a box of width at least $s/4$ on every coordinate. No zero-width contacts are needed.

Meter $j$ charges its own grade slider at unit price, every other slider at $\eta=1/(8s(n+d))$, and the rail at $P_j=1+M_j$. At any integer grade $b$ in range use the same total limit as the [original compiler](../../lab/filtration.py),

$$
B_j=3P_j+2(1+b_j).
$$

For a clique let $h_j$ be its maximum grade on axis $j$. At the common lower corner the price on this meter lies in

$$
[h_j+1/2,\ h_j+3/4).
$$

The grade coordinate costs $h_j+1/2$. Every other coordinate is at most $3s/2$, so their combined charge is less than $1/4$. This lower corner is the simultaneous cheapest point. Consequently the intersection is affordable precisely when all its nodes have grade at most $b$. The result is unchanged under simultaneous errors of at most $1/8$ in each one-way cap, provided the requested comparisons between budgets still hold. The smallest possible gate price is at least $1/2$, so even with these errors the cut condition $1+b_j+1/8-m_j<P_j$ holds.

## Why the whole diagram survives

The nerve of the affordable cubes has a vertex per affordable node and exactly the chains as faces. As the budgets increase these identifications are compatible with inclusion. The [box proof](../gates/gate_roundtrip.md#one-handle-per-box-intersection) compares the entire space of affordable timed plays with the barycentric subdivision of this nerve, including stops and reversals. The original [projection from chains](filtration.md#the-finite-diagram-theorem) then recovers the requested input spaces and maps up to natural homotopy equivalences. This proves the claim for all integer grades in range where a target was prescribed. It makes no promise that the two constructions change at exactly the same intermediate real readings.

The [constructor](../../lab/cube_diagram.py) uses exact rational prices and one extra coordinate per node. The [tests](../../lab/test_cube_diagram.py) read back the actual intersections, check every overlap and separation margin, and compare every affordable face at every integer grade for the square, two winding examples, an empty first level with skipped grades and both [reference-choice games](axis_gap.md). The number of nodes can be exponential in an input simplex dimension.

Representing graphs by congruent cubes is classical [graph cubicity](https://arxiv.org/abs/0810.2697). The present argument combines that idea with ordered face labels, small positive cross-charges, the simultaneous price test and reversible path recovery. No dimension optimum, historical priority, physical fit, fabrication or formal verification of the whole construction is claimed.

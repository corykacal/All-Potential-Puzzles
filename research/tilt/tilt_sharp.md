# The price of a common arrival axis at degree three

In the [known-pad experiment](tilt_three.md#statement-and-cost), one choice of terminal axis for the whole board has three distinct costs.

* **Feasibility.** Three tilts using $Z$ once, last, are possible exactly when the vertices split into two acyclic classes. This extends the [two-exit criterion](tilt_gap.md#three-tilts-for-every-connected-graph-if-volume-can-grow) to three exits.
* **Space.** Among feasible inputs the worst-case cost is quadratic in both open cells and box volume. An explicit family drops from quadratic to linear in **both** measures by varying the final axis per arc, still with three tilts. Its quadratic lower bound allows earlier uses of $Z$ for first-return witnesses of at most three commands ending with an actual $Z$ move.
* **Variety.** A seven-pad tournament rules out a common final $Z$ move for first-return witnesses of at most three commands, even allowing earlier uses of $Z$. If each pad has a designated arrival axis and every route uses all three axes, **three different arrival axes** are necessary and sufficient on this example. [Six commands restore a common axis](#why-the-length-bound-matters).

The graph is finite, nonempty, with indegree and outdegree at most three after ignoring loops and merging parallel arcs. Each vertex has a distinct marked pad. A signed axis command moves one bead to the end of its open lattice interval, possibly waiting. Observe only settled cells. All constructions have connected open cells and realize exactly the out-neighbors as other pads reachable without an internal pad stop under arbitrary commands. Each arc has a unique shortest word of length three, chosen knowing the source and desired destination. Splitting at pad visits gives the deadline-three relation too, triples shortest distances and preserves the count of shortest paths. Reset may need manual replacement.

The unrestricted universal depth [remains three or four](tilt_degree.md). We give another three-tilt class below, all digraphs with at most three distinct neighbors per vertex counting both directions together.

## The two horizontal orders

Suppose each arc has a witnessing word of at most three commands moving on $Z$ just once, last. Every pad with predecessors has a single arrival sign since it is an endpoint of a nontrivial $Z$ interval. Color by that sign, assigning arbitrary signs elsewhere. One-sign arcs strictly increase or strictly decrease $Z$. Thus each class is acyclic and a one-sign path on $h$ vertices needs at least $h$ layers.

Conversely let $h$ be the greatest number of vertices on a one-sign path for a given acyclic coloring. Give each vertex a $Z$ group equal to its sign times the longest one-sign path ending there, counted in vertices. Every predecessor is on the correct side.

We must fit three outgoing arcs into two horizontal launch axes. Simply picking an axis to use twice could impose incompatible betweenness requirements. Instead color the square of the underlying undirected graph greedily in at most $6^2+1=37$ rounds. Each vertex and its successors all have different rounds.

1. Sweep the rounds forward for $X$, then independently backward for $Y$. In sweep step $r$ starting at one, assign every vertex in that round a group. If it has three successors and two or more are earlier in this sweep, select two earlier ones. Set its group to the smaller of their groups plus $2^{-r}$. Without a selected pair use $2^{-r}$.
2. Earlier groups are multiples of $2^{1-r}$ and different rounds have different reduced denominators. Hence each selected pair straddles its source strictly. Exactly one sweep selects a pair for any source of outdegree three. Launch this pair on the sweep axis and the remaining arc on the other horizontal axis. For smaller rows use distinct axes.

Each sweep has constantly many possible groups. With $k=\lceil\sqrt n\rceil$, use the [pair labeling](tilt_gap.md#coordinates-that-distinguish-neighboring-pairs) in order $Z,X,Y$, processing groups in increasing order with fresh consecutive ranges. Each axis value can occur at most $k$ times. Avoid earlier labels within undirected distance two. For each earlier axis, also forbid any reuse creating a duplicate ordered coordinate pair on a diagonal or ordered neighboring pair. To do so at vertex $i$, for each $j$ in its closed neighborhood forbid current-axis labels already paired with the earlier-axis value of $j$. Two such $j$ cannot have the same earlier-axis value by distance two. At most $2\cdot 7^2 k$ labels are forbidden by these cross checks. A $Z$ group of size $s$ needs at most $37+s/k$ values since there is no earlier axis. Each horizontal group needs $O(k)$ values. The box dimensions are therefore $O(k),O(k),O(k+h)$.

An arc launching on $U$ changes the coordinates from source to target in order $U,V,Z$, where $V$ is the other horizontal axis. Use pitch 12, a one-cell backward cap on each second and third leg and the [in-flight connections](tilt_three.md#joining-disconnected-inputs). The [three mixed-key checks](tilt_three.md#checking-every-possible-stop) hold because reciprocal routes both finish on $Z$. At a launch bend reversing may go directly to the opposite bend across its own source, which is another permitted choice. At the second bend reversal goes only to a cap and back. The common sign makes the destination the only pad reachable on its arrival line. Thus the additional launch preserves the stated contracts.

## A ladder with quadratic cost

Use $m\ge3$ rows of pads $p_i,b_i$ numbered from zero. Use reciprocal rungs $p_i\leftrightarrow b_i$, reciprocal diagonals $b_i\leftrightarrow p_{i+1}$, and forward rails $p_i\to p_{i+1}$ and $b_i\to b_{i+1}$. The two rails give a feasible coloring.

All reciprocal edges force opposite signs. Thus all $p_i$ have one sign and all $b_i$ the other. The two rails move in opposite $Z$ directions and the rung signs force the gap to grow. Consequently

$$|Z(p_i)-Z(b_i)|\ge 2i+1.$$

Consider just the final intervals for $p_i\to b_i$. They are disjoint as sets of cells because a maximal interval has a unique endpoint of the prescribed sign, and the target pads differ. Their lengths sum to at least $m^2$. This proves the quadratic bound even counting only open cells. The preceding construction gives the matching order since $h\le n$.

**Allowing earlier vertical motion.** Require the first-return contract and one first-return witness of length at most three per arc ending with an actual $Z$ move. For an incoming $i\to j$ and outgoing $j\to k$, if $i\ne k$ and $i\to k$ is absent, the launch cannot use the incoming final axis. Indeed apply the launch command at the stop just before the arrival instead. It takes the bead to the same launch endpoint, bypassing the pad stop at $j$, and the remaining suffix reaches $k$. All internal stops are inherited from the two witnesses. This violates first return.

For each interior row the following list pairs each possible destination with one such predecessor.

| Source | Destination and forbidden shortcut source |
|---|---|
| $p_i$ | $(b_i,p_{i-1}), (b_{i-1},b_i), (p_{i+1},b_{i-1})$ |
| $b_i$ | $(p_i,p_{i+1}), (p_{i+1},b_{i-1}), (b_{i+1},p_i)$ |

Drop waits and combine consecutive commands on one axis into the last one, deleting any resulting waits. If the last pair would combine to a wait the witness already visited its destination, impossible. Thus all interior launches are horizontal and there is no room for a second vertical move. Restrict the sign and gap argument to the interior rows to get $(m-2)^2$.

## The same ladder in a strip

Use reversible rungs with orders $Y,Z,X$ from $p_i$ and $X,Z,Y$ from $b_i$. Omit **both** caps for these paths so the reverse word exactly retraces them. For all other arcs from $p_i$ use $X,Y,Z$ and from $b_i$ use $Y,X,Z$ with both caps.

For lane $\ell=0,1$ indexing $p,b$, set $s=(-1)^i$ and $t=1+2(i\bmod16)+\ell$. Use $(a,b)=(s,-2s)$ in lane zero and $(-2s,s)$ in lane one. Before scaling by four use

$$((a+2)32+t,\ (b+2)32+t,\ 10+4i+5s+\ell).$$

The nonrung exits straddle their source when both exist. In lane zero the comparison groups on $X$ are $2s$ and $-s$ around $s$. In lane one the same holds on $Y$. Each nonrung arrival comes from an adjacent row, hence all such arrivals to a given pad come from the same vertical side.

Every route stays, in unscaled $Z$, within 11 of $10+4i$ for its source row $i$, including the cap. Any two routes coming within one lattice step therefore have source rows differing by at most five, and their endpoint rows differ by at most seven. In that window every axis individually distinguishes all vertices. For $Z$, opposite parities would require a multiple of four equal to $10$ or $10\pm1$, impossible. So the mixed-key argument applies locally. A rung shares its middle line only with its exact reverse and uses a dedicated axis at each endpoint. On a rung the only options are to retrace or continue. Every other reciprocal pair finishes on $Z$. The input is connected, so no joining corridors are needed. Two box sides are bounded independently of $m$ and the third is linear. Distinct pads give a matching linear lower bound.

## A tournament needing variety

Use the [Paley tournament on seven vertices](https://cgi.cse.unsw.edu.au/~sergeg/papers/Fvst.pdf#page=4) with arcs $i\to i+d$ for $d=1,2,4$ modulo seven. Each out-neighborhood is a directed triangle. No four vertices induce an acyclic tournament since a source among those four would have the triangle as its other three vertices. This precludes splitting into two acyclic classes. Suppose each arc has a first-return witness of at most three commands ending with an actual $Z$ move. For $j\to j+d$ use predecessor $j-2d$ in the shortcut argument, since $3d$ is not an allowed difference. Thus no reduced witness can launch on $Z$. With at most three commands, any remaining earlier $Z$ move would be consecutive with the final one and can be combined with it. The two-class obstruction applies again.

Now require a designated arrival axis per pad and a first-return witness per arc moving once on each of the three axes. All pads then differ on every coordinate since each pair has an arc. Thus the three launches at each pad are distinct signed commands. A launch cannot use that pad's arrival axis, by the same shortcut argument.

Suppose only two arrival axes are used, say $Y,Z$. Partition by arrival axis. Cross-class arcs must launch on $X$ since they cannot launch on either endpoint's arrival axis. Each vertex must have at least one successor in its class. Moreover the two vertices with minimum and maximum $X$ can launch on $X$ at most once each. Each of these two vertices needs at least **two** successors in its class.

Each class has at least three vertices, so the smaller class is a directed triangle. Every such triangle is an in- or out-neighborhood. Indeed there are $\binom73-7\binom32=14$ directed triangles by counting the transitive ones by source. The seven translates of each of $\{1,2,4\}$ and $\{3,5,6\}$ are distinct (the cyclic gap sequences differ up to rotation) and are directed triangles. For an out-neighborhood the omitted source has no successor in its own class. For an in-neighborhood the omitted vertex dominates the remaining triangle in its own class. Only that vertex has two or more successors in its class. Both cases contradict the launch requirements.

Here is a three-axis witness. Each column lists one pad. Add one to each coordinate and scale by twelve. In each launch string read the digits in increasing order of destination index, with $0,1,2$ denoting $X,Y,Z$. The middle axis is the unused one.

| Pad | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| $X$ | 4 | 6 | 0 | 2 | 5 | 1 | 3 |
| $Y$ | 5 | 2 | 4 | 1 | 6 | 0 | 3 |
| $Z$ | 2 | 4 | 5 | 6 | 1 | 3 | 0 |
| Arrival | 0 | 1 | 0 | 1 | 1 | 1 | 2 |
| Launches | 212 | 202 | 221 | 200 | 020 | 220 | 100 |

Direct comparison gives distinct signed launches separate from the arrival axis and a common arrival sign at each pad. There are no reverse arcs, so the two-cap proof applies immediately. The two-axis exclusion depends on the stated restrictions. It does not rule out, for example, sharing a launch and splitting at the first bend.

## Why the length bound matters

Six commands suffice with a common final $+Z$ move for **every** input of the stated degrees. Replace each arc $i\to j$ by $i\to u_{ij}\to j$ with a private new vertex. Assign positive signs to original vertices and negative signs to the new ones. Both classes are independent, so the [two horizontal orders](#the-two-horizontal-orders) construction applies with $h=1$. Unmark the new pads without changing any open cells.

Read a walk at all the expanded pads and remove repeated visits to the same pad. Between distinct consecutive original pad visits it must go through exactly one intervening $u_{ij}$. Conversely both halves of each arc can be followed. Thus the original first-return relation is exact. The unique shortest word for each arc now takes six tilts, with $-Z$ third and $+Z$ last. The expanded graph has at most $4n$ vertices, so even the ladder fits in $O(n^{3/2})$ volume by this method. No optimality of the six-command construction is needed.

For the seven-pad example the following check from the repository root gives 16,258 open cells and verifies all 21 shortest words and their multiplicities.

~~~python
from lab.test_tilt_sharp import fixed, first_returns

rows = [set() for _ in range(7)]
via = {}
for i in range(7):
    for j in sorted((i+d) % 7 for d in (1, 2, 4)):
        via[i, j] = len(rows)
        rows[i].add(len(rows))
        rows.append({j})
cells, pads, words = fixed(rows, [1]*7 + [-1]*21)
assert len(cells) == 16258
for i in range(7):
    found = first_returns(cells, pads[:7], i)
    expected = {j: (words[i, u] + words[u, j], 1)
                for (src, j), u in via.items() if src == i}
    assert found == expected
    assert all(len(w) == 6 and w[2::3] == (-3, 3) for w, _ in found.values())
~~~

## Three neighbors in total

Whenever the underlying simple graph has maximum degree three or less, three tilts suffice in a box of side $O(\sqrt n)$, with either or both directions allowed independently on each edge. Subdivide each undirected edge once and properly edge-color the resulting bipartite graph with three colors. Here is a direct proof of this instance of [bipartite edge coloring](https://www.sciencedirect.com/science/article/pii/S0095895685710118). Insert incidences successively. For a missing edge choose colors $a,b$ absent at the first and second endpoint respectively. If distinct, swap $a,b$ on the alternating component of the first endpoint. This cannot reach the second, as it would start with $b$ and end with $a$, giving an even path between opposite sides. Now $b$ works at both ends.

Use the ordinary pair labels and in-flight connections. For each original edge use the two incidence colors as its endpoint axes and the third axis in the middle. For a reciprocal edge omit caps as on the reversible rungs. For a one-way edge add the usual two caps in the prescribed direction. Endpoint lines are exclusive by the coloring, with the same mixed-key protection as before. This construction also handles the bidirected complete graph on four vertices, which has no acyclic two-coloring.

The $O(n^{3/2})$ open cell and volume bounds are sharp in worst-case order under first returns. Start with a [hard pair of permutations](tilt_bound.md#two-choices-force-a-large-cut) on $m$ vertices. Split each vertex into an entry and an exit joined by an arc from entry to exit. Send each original arc from its source exit to its target entry. Each new vertex has at most three neighbors. Given any first-return realization, unmark all exits. Between consecutive distinct entry stops, the old pad trace after dropping repeated stops must go from an entry to its exit to the next entry. Conversely concatenate these two witnessed arcs. This realizes the original pair under first returns, so $2m$ vertices can require $\Omega(m^{3/2})$ cells.

## Reproduction

Run `python -B lab/test_tilt_sharp.py`. The [checker](../../lab/test_tilt_sharp.py) builds the actual open cells, explores all settled positions until a pad stop, compares each shortest word and multiplicity, and flood-fills for connectivity. Tests include the seven-pad certificate and all 128 sign assignments, repeated strip coordinates, the shortcut premise on every interior row, both ladder layouts, random acyclic colorings and reversible subcubic examples. This is discrete model evidence. No physical trial or tolerance bound is inferred.

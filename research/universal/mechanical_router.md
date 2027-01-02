# A captive cube with several arrivals at one visible dock

Move a square pointer from the left to the center, then to the right. Choose one of two entry routes and one of two exits. The second entry can reach only the second exit on budget. The first entry can reach either, but choosing the exit **after** arrival may be too late. The same pointer position hides two different depths of a captive cube.

This is a passive channel design. Every change of depth costs physical travel. No separate selector can be reset for free. The following construction realizes any finite input-output relation and, more strongly, any specified nonnegative integer factorization of the counts of optimal route components. It gives a point dock in the zero-clearance idealization and a neighborhood per register with positive clearance.

## Try two entrances and two exits

Use labels 0 and 1. There are two registers.

| Depth at the center | Entries reaching it | Exits available immediately |
|---|---|---|
| Low | 0 | 0, 1 |
| High | 0, 1 | 1 |

The counts of optimal routes, in entry rows and exit columns, are \(\left(\begin{smallmatrix}1&2\\0&1\end{smallmatrix}\right)\). The two possibilities for 0 to 1 have the same visible trace. A player who entered by 0 and arrived high cannot now take exit 0 on budget. Someone who knows the desired exit in advance can plan accordingly.

The moving part is a rigid cube held against rotation on three perpendicular translation guides. Its slender vertical stem connects it to the external carriage. Read only the carriage's \(x,y\) position. Charge

\[
\ell=\operatorname{Var}(x)+\operatorname{Var}(y)+\operatorname{Var}(z)
\]

on the cube center. This is summed axis travel, including hidden travel and simultaneous motion. At zero clearance it also equals Euclidean arclength because every channel is axis aligned. With clearance, Euclidean arclength is a different score. A **unit stroke** here means a complete leg at its optimum cost, normalized to one. The raw distances below specify that unit. Each primitive pitch traversal costs positive travel. A leg includes bends and need not be a single straight gesture.

For this example take pitch \(p=8\) mm, cube half-width \(r=1.5\) mm, channel half-clearance \(\delta=0.25\) mm, square stem half-width 0.5 mm and access-slot half-width 1 mm. The nominal centers of the two docks are \((80,0,-8)\) and \((80,0,8)\) mm. The stroke cost is **150 mm**, or 300 mm for the whole transfer. The thinner ideal centerline graph has 82 vertices and 84 unit edges. The construction and measurements below explain these numbers.

For a paper replay, move one pitch in positive x before each side step below, then once more at the end of each row. Start at the origin. These are centerline instructions. Apply the clearance adjustment below to attain 150 mm per row.

| Leg | First three side steps | Next three | Last three |
|---|---|---|---|
| Entry 0 to Low | \(+y,-y,-y\) | \(+z,-z,-z\) | \(+y,+y,-y\) |
| Low to exit 0 | \(-y,+y,+y\) | \(-z,+z,+z\) | \(-y,-y,+y\) |

For a harder test, change only the fifth side step of the first row to \(+z\). The pointer still shows exactly the same entry trace, but the cube lands high. Getting back to a route for exit 0 then requires at least one backward edge, costing at least 13 mm beyond the whole-trip optimum by the bound below.

## A finite runner that realizes exactly a grid graph

Take a finite union \(G\) of closed axis-aligned lattice edges of pitch \(p\), including their endpoints. Let \(D_s=[-s,s]^3\). Remove material for the tunnel \(G+D_{r+\delta}\), a Minkowski sum. Also cut an access slot over the **actual projected graph** in the \(x,y\) plane, enlarged by a square of half-width \(b\). Extrude it vertically from the lowest tunnel floor through the top. Keep a closed bottom, side walls and adequate material above every tunnel. If the stem half-width is \(a\), require

\[
0\le\delta,\qquad a+\delta\le b<r,\qquad p>4r+2\delta .
\]

Allow boundary contact. Hold orientation fixed, exclude flex, disassembly and independent stem motion, and give the external guides sufficient range. **The reachable center geometry inside the housing is exactly \(G+D_\delta\)**, component by component. For a center in this set the cube fits the tunnel and the stem fits the slot. The converse needs care because the slot goes through other depth levels.

Given a proposed center \(v\), choose a cube corner \(u\) by moving each coordinate a distance \(r\) away from its nearest grid plane. At a tie or on a plane choose either applicable direction. Every coordinate of \(u\) is at least \(r\) from the nearest plane. In particular its projected point cannot be in the slot. Each projected edge fixes at least one horizontal coordinate to a grid value. This works even at projected crossings, vertically projected points and around open regions enclosed by the projection. Do not cut out the whole region between projected lines.

If the cube fits, this corner belongs to the tunnel. For each coordinate and any closed interval \(I\) with grid endpoints, including a singleton,

\[
\operatorname{dist}(u_i,I)\le r+\delta\quad\Rightarrow\quad
\operatorname{dist}(v_i,I)\le\delta .
\]

Indeed, if \(v_i\) is outside, its closest endpoint of \(I\) is either the chosen nearest grid value, in which case the offset increases that distance by \(r\), or at least \(p/2\) away, too far even after subtracting \(r\). Apply this to the three projections of the **same** tunnel edge. This proves the converse. The roof prevents removal as well. The cube cannot pass through the thin slot, since the same corner misses the slot at every height. At \(b=r\) a vertical bypass through a projected crossing can open. The strict width inequality matters.

Enclosed islands in a layer need a support path in the assembled housing. In a rectangular block with outer margins of full grid cells, each open patch of remaining material inside a grid square can reach the vertical line through the square's center. Move its horizontal coordinates toward the center of that square. A grid interval that was more than the cut radius away remains so, since every cut radius is less than \(p/2\). The central line runs down to the solid base. This addresses connectivity of the ideal housing, not stiffness or a layer-by-layer assembly sequence.

## Writing a route into channels

Describe the graph in pitch units. Give every public label a distinct zero-based integer fitting in \(d\) bits, using the same width on both sides. Give the live registers distinct indices in \(h\) bits. A width can be zero for a single choice. Register \(r'\) permits the rectangle \(I_{r'}\times J_{r'}\) of entries and exits. Remove registers with an empty side. To realize an arbitrary nonempty relation, one possible choice is a register for each nonempty input row with precisely its allowed output set.

Write the bits of a label from most significant to least as displacements with magnitudes \(2^{d-1},\ldots,1\), positive for 1 and negative for 0. Their sum is \(Y_i=2i-2^d+1\). For a register use the same convention giving \(Z_{r'}=2r'-2^h+1\).

**A digit of value \(v\)** on axis \(u\) uses the following six straight runs. Subdivide every run into unit lattice edges.

~~~text
x +1     u +1     x +1     u +v     x +1     u −1
~~~

The first and last side motions cancel. They make the first and last signs independent of the bit. The digit advances three columns, displaces \(u\) by \(v\) and costs \(5+|v|\) pitches in the ideal graph. To erase a word process its digits in reverse order with opposite values, using the same six runs.

For each \(i\in I_{r'}\), start at \((0,0,0)\), write \(i\) on y, write \(r'\) on z, erase \(i\) on y, then advance one final x pitch. Take the union of these traces. Every incidence arrives at \((L,0,Z_{r'})\), where \(L=3(2d+h)+1\).

For each \(j\in J_{r'}\), make the same trace using label \(j\) and **complemented register** \(2^h-1-r'\). Apply \((x,y,z)\mapsto(2L-x,-y,-z)\) and traverse the result backward. This gives the exit half from the very same dock to \((2L,0,0)\). The double reflection is useful when a player can turn early. It prevents an extra reversal discount at the dock.

### Why branches never silently exchange identities

At a digit of magnitude \(s\), distinct prefix addresses before that digit are separated by at least \(4s\). The first unit jog is common to both alternatives. At the second column their two signed segments meet only at the shifted parent. Neighboring parents' ranges are disjoint. At the third column the children are at least \(2s\) apart, so their one-unit jogs are disjoint too. The same geometric argument read backward applies to erasing a digit. Reversing the three erasure runs \(+1,-v,-1\) gives precisely \(+1,v,-1\). Other fixed coordinates separate distinct copies. Between columns the only edges run in x.

Thus a write is a branching tree and an erase its merger. Pruning unused traces leaves a branch for register \(r'\) on the row \(i\) exactly when the incidence is allowed. Erasing the row takes place separately at each depth. Every directed trip chooses one entry, one common register and one exit, and all such choices occur exactly once.

Give every vertex its elapsed unit-edge count from the start along a directed trace. This value agrees where traces coincide because the magnitude and timing of each digit are fixed. It increases by one on every forward edge. In the undirected physical channels the reverse of an edge is possible but decreases this value. Consequently all optimum walks in the zero-clearance graph are precisely the directed trips. There is no free register reset. On an ideal trip, even the \(x,y\) trace as a function of carried distance is independent of the register for fixed entry and exit labels. The user may feel depth or observe a pause. Concealing the external carriage or assigning control of depth to another player is an information-design question separate from the projection claim.

## Separate ports and exact integer products

To have physical entry and exit points instead of common endpoints with route labels, omit the initial y write in each half. Start the entry at \((0,Y_i,0)\) and finish the exit at \((2L,-Y_j,0)\), recomputing \(L\) from the remaining digits. The proof is unchanged. An incompatible port pair has no path on the two-stroke budget. It can be disconnected or cost more.

More generally let \(A_{ir'}\) and \(B_{r'j}\) be nonnegative integers. Choose a common width \(k\) large enough for the largest multiplicity, so \(2^k\) is at least that large. During each depth write do the following.

1. Multiply every register displacement by \(2^k\).
2. Append \(k\) low digits encoding an occurrence index from 0 up to the requested multiplicity minus one. Retain precisely these traces, none for a zero entry.
3. Erase only the low digits, then proceed as before. On the exit construction complement the register bits before reflecting. The erased occurrence bits need no complement.

The actual point dock for register \(r'\) is now at depth \(2^k Z_{r'}\) pitches. The prefix separation proof applies to the combined word and the separate erasure. For independent ports there are exactly

\[
\sum_{r'}A_{ir'} B_{r'j}
\]

two-stroke route components for that pair. This realizes the discrete, equal-leg case of the [dock factorization](../boards/dock_rank.md#the-factorization-at-a-station) at zero clearance. Here the letters \(A,B\) count leg components, whereas the dock note uses those letters for costs. Zero products denote failure at this budget. The [separator argument](../boards/dock_separator.md) concerns what point separators force, with additional assumptions for connected optimal spaces. Here several components per pair are deliberate. At positive clearance no claim that an exact state is compulsory is needed. Depth always costs travel, so the [free internal winding example](universal_interfaces.md) uses a different motion rule.

For example,

\[
\begin{pmatrix}2&0\\1&1\\0&3\end{pmatrix}
\begin{pmatrix}1&2&0\\0&1&2\end{pmatrix}
=
\begin{pmatrix}2&4&0\\1&3&2\\0&3&6\end{pmatrix}.
\]

With \(d=2,h=1,k=2\), one leg has 22 advancing columns and 49 unit edges. Two physical dock points suffice for this example at zero clearance.

## Sharp travel accounting for a thick channel

Here is a sufficient positive-clearance regime. The runner dimensions imply \(\delta<p/6\), since \(r>b\ge\delta\). Let \(D_y\) be the number of y digits per leg, \(2d\) with common endpoints or \(d\) with separate ports. Set \(D_z=h+2k\), with \(k=0\) for incidence alone. Let \(E\) count all unit edges on a leg and \(R\) count sign reversals in each axis separately, ignoring intervening moves of other axes. Explicitly, with \(m=2\) for the common endpoints or \(m=1\) for separate ports,

\[
\begin{aligned}
L&=3(D_y+D_z)+1,\\
E&=L+m(2^d-1+2d)+(2^{h+k}-1+2(h+k))+(2^k-1+2k),\\
R&=\max(0,2D_y-1)+\max(0,2D_z-1).
\end{aligned}
\]

Each digit has one internal sign reversal and consecutive digits on the same axis have one between them. X never reverses on a directed trip. The second half starts its used side axes in the negative direction, the final direction of the first half. The cost of a leg is exactly

\[
T=pE-2\delta R .
\]

Every compatible trip costs at least \(2T\) and can attain it even with a pause at the exact dock center. At other points of the thick dock the intermediate travel can be distributed differently. For the opening board \(d=h=1,k=0\), giving \(E=19,R=4\).

**A synchronized physical lift.** On the incoming leg, end the first and middle side runs of each digit at their nominal coordinate minus \(\delta\). End the final jog at its nominal coordinate plus \(\delta\), except that the last jog on each axis reaches its exact nominal finish. All x advances use their exact pitch. While one axis moves the others stay in their current slabs. The middle run still costs \(p|v|\) whichever sign was taken. Each axis's first and last jog save \(\delta\) each, and every other jog saves \(2\delta\). These savings sum to \(2\delta R\). Reflect and reverse this lift for the outgoing leg. Thus even with clearance one can keep the same visible trace at the same elapsed carried distance across alternative hidden choices. This does not require every optimum to have that timing.

### Proof including attempted shortcuts

Map each coordinate's closed slab of half-width \(\delta\) about a lattice value to that value, linearly rescaling the intervening bands. This maps the allowed geometry to \(G\). At most one coordinate can be in an open band at once. Record one graph step whenever that coordinate reaches the next slab. Starting and ending at exact lattice positions, a finite-length play makes finitely many such steps. An incomplete excursion returning to the same slab can only add cost.

For a walk with \(N\) edges and \(r_w\) reversals, the minimum cost is \(pN-2\delta r_w\). Each open-band traversal costs \(p-2\delta\). The first departure and final arrival on a used axis cost \(\delta\) apiece. Two consecutive steps of that axis in the same direction need \(2\delta\) inside the intervening slab. A reversal can leave from the very boundary just reached. These bounds are attained by leaving each unused axis at its last entry boundary until needed and centering at the finish. This is the travel argument of [Crossbar](crossbar_travel.md) applied to a thickened graph.

For a complete trip put \(N_0=2E\) and \(R_0=2R\), or use \(E,R\) for one leg. If a walk uses \(b'\) backward edges then \(N=N_0+2b'\). Keep the first crossing from each elapsed level to the next. These retained steps are in increasing level order. Gaps between retained steps consist of equal numbers of backward and forward edges, so at most \(b'\) such gaps are nonempty.

In the retained sequence the only uncertain signs within a digit are those in its middle run of length \(s\). They cannot change during that run without a gap. A continuous directed subwalk through a signed segment stays on its chosen branch. The first and last jogs have fixed opposite signs. A middle run broken into \(1+g\) pieces therefore contributes at most \(1+2g\) reversals including the jogs. Signs at joins of digits are unchanged. The retained word has at most \(R_0+2b'\) reversals. Restoring each discarded step adds at most two in its own axis subsequence. Hence

\[
r_w\le R_0+6b',\qquad
\ell\ge pN_0-2\delta R_0+2b'(p-6\delta).
\]

Every walk with a backward step costs strictly more. This proves the optimum and excludes a new incompatible trip at that price. The bound \(p/6\) is sufficient. No necessity claim is made.

## Why each optimal word gives exactly one contractible component

Take continuous plays with fixed endpoints in the uniform metric, allowing pauses, and keep the summed variation score. Distinct optimal words cannot deform into each other. After the slab map they give distinct directed edge paths in a graph. Equivalently, an interior midpoint of an edge used by just one of two different directed paths has a neighborhood missed by the other. There are finitely many words, and every path of a given word passes through all its projected edge midpoints.

Fix one optimal word. Equality in the slab bound forces the motion of each axis to be monotone between successive reversals. Every reversal attains the shared slab boundary and stays there between the two opposite band traversals. No partial band excursion returning without a crossing can remain. These facts let us contract the entire family continuously without choosing a discontinuous first hitting time.

* On the projected graph assign two nonnegative continuous triangular bump functions to each used edge, positive respectively in the first and last open thirds of that oriented edge and zero elsewhere. Pull them back along the original play. Each has positive time integral. Use its time average \(\int t f(t)\,dt/\int f(t)\,dt\) as a marker. The positive times for one bump form an interval because its band is traversed monotonically once. The markers are strictly ordered and depend continuously on the path.
* In each physical band collapse the outer thirds to the adjacent slab boundaries and stretch the middle third linearly across the band. Leave slabs fixed. Interpolate from the identity to this scalar map on each axis. Every intermediate play lies in the same thick edges and vertex boxes. Monotonicity and every required turning value are preserved, so cost is unchanged. After this operation each edge traversal is contained between its two original markers. Between successive pairs the path stays in the appropriate vertex box.
* Reparametrize time by the increasing piecewise linear map taking a fixed list of equally spaced marker times to the original ones, with endpoints fixed. Interpolate this time map from the identity. The path family now has common edge windows and common intervening vertex windows.
* Choose a fixed reference play with that word and the same windows. Within an edge window traverse the band with other coordinates parked. Within vertex windows make the required same-direction slab travel and endpoint adjustments. Interpolate pointwise to this reference. Each shared window lies in one convex box, either a thick edge or a vertex box. For each axis the interval between opposite band crossings is pinned to the same extreme value in both plays. The pieces on either side have the same monotonicity in both. Convex interpolation therefore preserves every reversal value, total variation and endpoint.

The marker dependence and time changes are continuous in the uniform metric. The four stages contract this word's plays to a point. In particular the integer product counts actual optimal path components even with the stated clearance. It counts neither the infinitely many schedules nor all paths after the budget is removed.

## Prior work and checks

* [Clos's switching networks](https://onlinelibrary.wiley.com/doi/abs/10.1002/j.1538-7305.1953.tb01433.x) concern connecting idle inputs and outputs in the presence of other calls. [Rectifier networks and biclique covers](https://arxiv.org/abs/1406.0017) give the closer precedent for factoring a relation through middle vertices. This puzzle moves one body and claims no concurrent traffic guarantee.
* [Wood's 3D orthogonal drawing algorithm](https://users.monash.edu.au/~davidwo/papers/Wood-GD98.pdf#page=1) supplies a general precedent for routing graph edges without unintended intersections. [King's cabled linkages, Theorem 1.2](https://arxiv.org/pdf/math/9811138#page=3) already realize compact quasialgebraic configuration sets. [Lozano-Pérez's configuration-space method](https://lis.csail.mit.edu/pubs/tlp/spatial-planning.pdf) underlies the solid-to-center reduction. The particular questions here are equal travel, retained route counts, projection and access for a finite runner.
* Run `py -3 -B -m unittest lab.test_mechanical_router` for the [independent graph and contact checks](../../lab/test_mechanical_router.py). They reconstruct the undirected union, compare all optimum words for the 81 two-register banks on two label choices per side, check larger and degenerate cases and evaluate the integer example. A separate shortest-path search with last-sign memory tests clearances at \((p,\delta)=(32,1),(61,10)\) in integer ticks. The synchronized lifts are replayed tick by tick, including sixteen choices of register and occurrence giving the same 2,364-tick screen trace at \(d=h=k=2\). The solid check cuts unit voxels around a projected loop and an unrelated crossing, tests erosion by a finite cube at integer placements and verifies a bypass when the access slot is too wide.

These are mathematical and in-memory checks. The proof assumes a rigid guide that does not allow rotation or lift, exact stated channel widths and a retained stem. A prototype needs guide design, assembly access, strength, wear, friction and blind handling tests. No printed or player-tested kit is claimed.

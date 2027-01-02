# Crown Relay

Slide toothed wedges onto a star of horizontal pegs. A cap called the crown fits over the ring and drops a single finger into a missing sector. Move that finger halfway around a six-sector ring while leaving at most two sectors empty. A change to the teeth on one seam takes the optimum from **four strokes to eight**. Allow only one vacancy and the second puzzle becomes impossible.

There is another game with the crown set aside. Reverse the seating height of every wedge. A six-sector ring takes **14 strokes** with two vacancies and **12** with three. The extra two strokes are the temporary installation and removal of a piece that belongs in neither endpoint.

These are exact results for a proposed guided packing puzzle. The seated contacts, permitted motions and occupancy rule are specified below. There is no prototype or free-motion locking claim.

## Play the six-sector puzzle

Number the sectors clockwise. Each has its own short wedge A and tall wedge B. Two parallel bores let either wedge sit low or high. Its corrugated vertical sides must fit both neighbors. The crown can sit only over short wedges. Its downward finger occupies one otherwise vacant sector.

* One stroke takes a seated object completely off, or seats one object from the table. Wedges travel radially. The crown travels vertically. Choose the bore or crown heading while off the fixture.
* A piece leaving its seat stops counting immediately. An arriving piece counts only at its stop. Move one at a time. No temporary parking halfway along a guide. An empty sector counts against the vacancy budget, including during a stroke. The finger counts as filling its sector.
* Keep all spare wedges available. Never force a fit. The number on a wedge must match its sector. The vacancy limit, numbering and stroke count are rules of play.

For a tabletop rehearsal, lay out six spaces in a circle. Write low or high on opposite faces of each wedge card. A short wedge asks the next clockwise neighbor for its own height. A tall wedge asks for the other height. Reverse this request at sector 6 on the second board. Check a request only when both positions contain wedges. A crown card in one slot ignores both neighboring requests and excludes every tall wedge from the table layout.

Begin with the crown at 1 and low short wedges at 2 through 6. Move the crown to 4, leaving five short wedges at any legal heights. Try first with one vacancy, then two.

| Board | Shortest sequence |
|---|---|
| Ordinary | Lift crown, insert 1 low, remove 4, lower crown at 4. |
| Reversed seam 6 | Lift crown, remove 2, insert 1 high, remove 3, insert 2 high, remove 4, insert 3 high, lower crown at 4. |

For a second challenge move the crown clockwise one sector at a time, spending exactly four strokes per transfer. After one circuit check the heights. On one board **every remaining wedge has changed height**. On the other all return unchanged.

## A generator using one contact per seam

Take $d\ge3$ numbered sectors with indices modulo $d$. Pick a reversal bit $e_i$ on each outgoing seam. A wedge at $i$ has height setting $z_i$ in $\{0,1\}$ and type $b_i$, zero for A and one for B. Two neighbors fit exactly when

$$
z_{i+1}=z_i\oplus b_i\oplus e_i.
$$

Here $\oplus$ is addition modulo two. A crown destroys contact across its position. Its disk forbids B everywhere. The parity $p=\bigoplus_i e_i$ defines the even or odd board. Changing one reversal requires altering one side of the two wedges assigned to that sector. The hub, guides, crown and other wedges stay the same.

To generate a normal starting ring, choose *any* cyclic string of heights. Install the unique type $b_i=z_i\oplus z_{i+1}\oplus e_i$ in each sector. For a crowned start, omit one sector, choose either height at its clockwise successor and propagate around the remaining path using only A. Then lower the crown. These recipes require no search. Moving the reversal locations without changing parity just renames low and high at selected sectors. Indeed $z_i\mapsto z_i\oplus t_i$ changes the reversal at $i$ by $t_i\oplus t_{i+1}$, and the equations for $t$ close exactly when the two parities agree.

## Why these are three-dimensional contacts

The following dimensions give one construction. Use $h$ for the height difference between the bores. Set $\alpha=\pi/d$, $R=2h/\sin\alpha$ and radial depth $3h$. A regular polygonal hub has apothem $R$. Its face normals $u_i$ point radially outward along the guides. Let $n_i$ be the horizontal unit normal to the radial plane halfway between $u_i$ and $u_{i+1}$, pointing toward sector $i+1$. In particular $n_i\cdot u_i=-\sin\alpha$. Let $x$ be horizontal position and $Z$ physical height.

Each wedge occupies $R\le x\cdot u_i\le R+3h$. Its local height $t=Z/h-z_i$ ranges from 0 to 4 for A or 0 to 6 for B. Define a triangular wave $T(t)=1-2\,\mathrm{dist}(t,2\mathbb Z)$, so $T(t+1)=-T(t)$. With amplitude $a=h/4$ and gap $g=h/8$, cut the two sides to

$$
n_{i-1}\cdot x\ \ge\ aT(t)+g/2,
\qquad
n_i\cdot x\ \le\ aT(t+b_i+e_i)-g/2.
$$

These are planar facets between consecutive integer heights. All dimensions scale together. At $d=6,h=5$ mm the apothem is 20 mm, radial depth 15 mm, short and tall bodies 20 and 30 mm high, and ideal matching gap 0.625 mm.

**Guides.** A keyed horizontal pin runs from the hub face to $R+4h$ along each axis at $Z=1.5h$. Use two radial through bores centered at local heights $0.5h$ and $1.5h$. Give the pin a non-rotationally-symmetric cross section contained within radius $h/4$ and matching bores. The mathematical guide fixes pitch, yaw, roll and lateral shift. The two tunnels are separated by solid material. Changing levels requires withdrawal. The hub face fixes the inward stop. The base can sit below $Z=0$.

**Crown.** A disk of radius $R+2h$ seats between $Z=5.5h$ and $6h$ on a narrow central post with a shoulder. A regular $d$-sided key gives $d$ indexed headings. Extend the key to $10h$ so the finger clears the assembly before the disk can turn freely. A cylindrical finger of radius $h/5$ centered on the selected axis at radius $R+1.5h$ descends to $Z=3.5h$. It clears the peg and intersects either height of a wedge in that sector. The disk clears the highest A by $h/2$ and overlaps even the lowest B by $h/2$. The finger stays inside the central portion of its sector, away from all neighboring wedges.

**Seam test.** Correct phase leaves a normal gap $g$ throughout the common height. Wrong phase gives overlap $2a-g=3h/8$ at either $Z=2h$ or $3h$. Both lie inside every possible body. On the nominal seam take the point at radius $(R+1.5h)/\cos\alpha$. Its projections on both guide axes are $R+1.5h$. It is farther than $2h$ from the bore axes and its distance to either far side plane is $2(R+1.5h)\sin\alpha$. Thus the overlap occurs in actual material. Nonadjacent sectors cannot meet. Each wedge lies strictly within angle $2\alpha$ of its axis, since at that angle the near side plane would already be at least $R\sin\alpha=2h$ away in the wrong direction. If $2\alpha\ge\pi/2$, positive radial projection alone gives the bound.

**Motion test.** An outward displacement $s u_i$ increases separation on both side planes by $s\sin\alpha$. The angular footprint shrinks toward the guide axis. A low or high A also passes radially under the seated disk. The blade stays clear of every other sector. Crown removal is vertical through empty space. Reverse any removal for insertion. Consequently every subset of a legal seated arrangement can be assembled in any order with those same poses, setting aside the vacancy budget. For a fixed arrangement the independent withdrawal distances also admit simultaneous motion, although the game scores single-object strokes.

At fixed seated poses this is a graph of pairwise incompatibilities. Vertices are **poses**, including $d$ different poses of the one crown. Incompatible poses share a piece or sector, violate one seam or pair a crown with a B. Legal assemblies are independent sets. Forgetting which bore and which crown heading were used changes that description substantially.

## A hidden difference in the collection of packable pieces

Record a set of physical identities from $A_1,B_1,\ldots,A_d,B_d,X$, with $X$ the crown. Ask whether there is *some* way to seat it. The answers are exactly the [extra-number construction in the timing trade](../spaces/face_trade.md#an-alternative-with-one-extra-number), with $k=d-1$.

1. Without the crown take at most one wedge per sector. Every proper partial choice works. Its occupied paths can choose their first heights independently.
2. For a full ordinary ring, summing the seam equations forces the number of B pieces to have parity $p$. This suffices by propagation, with exactly two height assignments.
3. The crown fits with every proper subset of the A pieces and nothing else. Its finger needs a vacancy and its disk excludes all B pieces.

Thus the visible collection of feasible sets has a top cycle over the field of two elements on the even board and none on the odd board. To see this directly, any full choice involving a B has a ridge retaining that B and belonging to no other full choice. Its coefficient in a cycle must vanish. The remaining candidates are the all-A set and the $d$ crowned sets missing one A apiece. Together they are exactly the boundary of a simplex on $d+1$ labels, and only the even board includes its last face. No larger set fills it.

There are $2^d+2d$ fully seated arrangements, counting heights and crown headings, on either board. At six sectors that is 76. Pick any fixed $d-1$ identities. The joint presence histogram agrees, even if one counts each registered arrangement separately. The crowned arrangements have the same visible inventories and multiplicities. For the ordinary rings some sector has neither of its labels tracked. Exchanging A and B there pairs the two parity families, each with two height assignments. This argument also preserves the histogram of positions, including absence, in all full assembly orders from empty, since every permutation of a final arrangement works. Tracking all $d$ short wedges detects the difference.

The statement concerns inventory observations. A height reading can reveal much more. The topology above belongs to the **existence of packings**. One cannot generally lift a sequence of feasible inventories while leaving retained wedges untouched. Even the two packings of a full allowed ordinary inventory have disconnected height choices. The next game measures the cost of this obstruction.

## Exact crown transfers

Begin with the crown at $i$ and all other sectors occupied by A. Finish with the crown at $j\ne i$, at circular distance $s$. Either final height assignment is allowed.

| Board | Least vacancies needed | Least strokes when feasible |
|---|---:|---:|
| Even | 1 | 4 |
| Odd | 2 | $2s+2$ |

On an even board the chain extends to the all-A ring. Lift the crown, complete the ring, remove $A_j$ and lower the crown there. These four events are mandatory.

On an odd board one vacancy cannot suffice. While the crown stays seated, removing one A forces the same A back into the same pose. At least one neighboring A remains to fix its height. Removing the crown permits its return or completion of the ordinary ring with a tall wedge in the missing sector. With one vacancy a full ordinary ring cannot change to a different ordinary ring. The two surviving neighbors fix both sides of any replaced wedge. The lone tall wedge must come out before the crown can return, which restores the original vacancy.

With two vacancies, compare the starting and finishing chains. Their common sectors form two open arcs between $i$ and $j$. On each arc the retained heights either all agree or all reverse. To see which, rename heights so the initial chain is all low and the sole reversal is the outgoing seam of $i$. The final chain runs through $i$, so in the odd case the two sides of $i$ require opposite heights. One open arc reverses, the other stays. The two choices reverse respectively $s-1$ or $d-s-1$ retained wedges, allowing an empty arc. Every reversal costs removal and reinsertion on top of the four mandatory events. Tall wedges cannot reduce this bound.

Sweep along the arc to be reversed. Lift the crown. Remove the next A along that arc, then fill the previous vacancy with its target A. Repeat until $j$ is empty and lower the crown there. The unchanged arc fixes the incoming height at the start of the sweep. This achieves the lower bound with at most two vacancies.

**Prescribed final heights.** In fact two vacancies suffice at the exact price $4+2c$ for any distinct crown addresses, where $c$ retained heights differ. The odd case was just proved. On the even board the alternative to zero changes reverses all retained heights. Keep the crown at $i$ and withdraw the next A toward $j$. Sweep that vacancy to $j$, reseating each intervening A reversed after removing its successor. Transfer the crown into the resulting gap. The vacancy is now at $i$. Sweep it around the other arc, filling it last next to the crown. If the crown address stays fixed, reversing all $d-1$ wedges costs exactly $2(d-1)$ by the same sweep from one end of the chain to the other, never lifting the crown.

### One circuit or two

Look only at fully crowned displays. Join adjacent crown positions if one can reach the other in four strokes with two vacancies. At those prices every retained wedge stays put. For a step from $i$ to $i+1$, keep the height of the wedge just before the vacancy as the second coordinate. Its update is

$$
(i,z_{i-1})\longmapsto(i+1,z_{i-1}\oplus e_{i-1}).
$$

Following the perimeter once adds $p$ to this coordinate. Consequently the undirected graph is **two $d$-cycles or one $2d$-cycle**. This realizes the two core partitions of [Ring Census](rings.md) by contact. It does not supply the hub edges of that game. At $d=3$ the graphs are precisely two triangles and a hexagon. A full circuit is a hands-on way to detect the seam parity.

## Rebuild a full ring

Begin and end without a crown. Choose any two full ordinary displays. Let $D$ be the set of stations whose heights change. For a nonempty proper $D$ let $r$ be its number of circular runs.

* With one vacancy, distinct ordinary displays cannot communicate. A visit to a crowned display can only return through the same opening, by the one-vacancy argument above.
* With two or more vacancies and a proper nonempty $D$, the minimum is $2(|D|+r)$.
* If every height changes, the minimum is $2d+2$ with two vacancies and $2d$ with three or more.

Think of wedge $i$ as encoding the ordered height pair $(z_i,z_{i+1})$. Its first entry gives the bore and their difference determines the type. A change of either entry requires replacing the seated pose. A run of $k$ changed heights touches $k+1$ such pairs. Remove the first affected wedge, then remove the next and seat the preceding target. Sweep to the end, replacing the last wedge. Runs have disjoint affected wedges, and the unchanged boundary heights permit this independently for each run.

When every height changes, all $d$ wedges need replacement. With just two holes the first final wedge cannot yet go in. Both adjacent wedges still in their original poses would disagree at their common ends with it, so its slot and both neighbors would need to be empty. A temporary installation and later removal are compulsory.

For the matching construction let old and new heights be $z$ and $y$. Remove wedges $d$ and 1. Install a temporary wedge at $d$ encoding $(z_d,y_1)$. Remove 2 and seat target 1. Continue until target $d-2$ is seated and sector $d-1$ is empty. Remove the temporary wedge and seat the last two targets. With three holes leave $d$ empty instead of installing the temporary piece. Both constructions include the three-sector case.

**Keep the holes together.** Borrow the [Three Empty Seats](../spaces/incidence_assembly.md) rule that every vacancy must belong to a single run, here allowed to wrap around the circle. The sweep with a temporary wedge obeys this rule. The price for reversing every height now stays at $2d+2$ for **every vacancy budget from 2 through $d-1$**. A route costing $2d$ has no temporary placements. Its first final wedge needs both neighboring slots empty, so it would split the gap unless the entire ring were empty. With $d$ holes, withdraw the whole ring consecutively and refill it in order. Thus the least vacancy budget attaining the lower price grows from three to the full circumference.

## Checks and fabrication limits

Run `python -B lab/test_solid_mission.py` from the project root. The [independent enumeration](../../lab/test_solid_mission.py) builds contacts from the opposing normal offsets at heights $2h,3h$, lists every assembly and links one-piece removals in both directions. It checks every observation set of size $d-1$, the return after one circuit, all 10,880 ordered ordinary endpoint pairs and 688 ordered crowned pairs across both parities for $d=3,4,5,6$. The tests passed. They check the seated model. Swept clearance and scaling rely on the geometry argument.

For a prototype, start with two neighboring wedges, a guide and one crown finger. Print wedges upright. Their side offsets change by at most half a horizontal unit per unit rise. A peaked bore roof, separate flat-backed pins and a crown printed finger-up should reduce support needs. Verify pin bending, bore clearance, insertion force, seating stops and disk tilt on samples. If each seam surface deviates by at most $E$ in its normal coordinate after guiding, $2E<g$ preserves the matching gap and the larger blocking overlap. The wave slope bounds the contribution of vertical registration error by half that error. This local estimate excludes angular play unless projected into $E$, and gives no guarantee about the post or blade. Material performance and player experience remain untested.

## Closest precedents

[US20100259000A1](https://patents.google.com/patent/US20100259000A1/en) uses movable wedge plates and pegs around a circular base. [Demaine and Demaine](https://people.csail.mit.edu/edemaine/papers/Jigsaw_GC/paper.pdf) connect edge matching, jigsaws and packing. [Chen, Wang, Song and Bickel](https://sutd-cgl.github.io/supp/Publication/projects/2022-SIGGRAPH-High-LevelPuzzle/index.html) optimize motion before extracting a first subassembly in interlocking solids. Here individual removal is easy. The challenge is rebuilding under a vacancy limit.

The parity test is the cycle case of [Harary's signed graph balance](https://doi.org/10.1307/mmj/1028989917). The two-sheet graph is a [2-lift in the sense of Bilu and Linial](https://arxiv.org/abs/math/0312022). [Bonsma's reconfiguration study](https://arxiv.org/abs/1402.1587) gives the established token addition and removal framework for independent sets with a lower occupancy threshold. The proposed connection combines a specific solid geometry, a trade on piece identities, the circuit experiment and the two exact vacancy prices. Historical priority is open.

# One ball, two decks and arbitrary finite route graphs

**What can we build from a transition table?** Every finite rooted **reversible multigraph** has a realization by straight channels in two decks, a plate with two openings per edge and one captive sphere. It preserves all complete edge records, including parallel routes and loops, with a positive clearance witness. For a **directed** system there is a different result. A layered board and a symmetric score reproduce every qualifying first-hit record up to a chosen horizon. Nobody needs to build a one-way bearing.

These are constructive results for a specified interface. A route graph can encode many states while giving away the secret of the original mechanism. Theorems about motion, scoring and information must stay separate. See [the model contract](../background/model_contract.md), [finite lifting](../background/lifting.md) and [universal limits](../background/universal_limits.md).

For example, each of the alternative routes in [Soundings](../background/universal.md#soundings) can be a parallel row carrying its original pair of resource charges. This preserves tests on the declared charges. Actual ball travel along the two axes is quite different. For a construction that transfers a continuous travel score under explicit geometric bounds, see [wall mazes and coupled tracks](../tilt/barrier_models.md).

## 1. Specify the instrument

Let $G$ have $n\ge1$ stations, a start $q_0$, a set of goal stations and $m$ individually named edges. Each edge has **two distinct ports**, numbered 0 and 1, assigned to its two endpoint stations. They may be at the same station. A dart is the ordered traversal from either port to its mate. Reversibility here means that both darts are available. It does not require them to share a label.

Keep the row identity and direction as the raw event. A legend can assign a command name, output word, resource vector and state observation to each dart or station. For example, two different rows can each report 'up'. Counting different row records and counting different words then give different results. The mission may inspect the record, charge for a free-looking crossing, require all rows, or stop at first arrival. Any unavoidable effect that changes future legal motion belongs in the state or a physical guard.

**What the player does.** Within the current upper station move to an incident port. Push the ball through, travel along the lower row, then push back up through the other port. Returning through the entry port is an unscored attempt at this interface. Lateral positioning inside a station and rolling past an opening without coming up are also quiet.

**When a move counts.** The reader commits the move at the upward arrival flank inside the port sheet (§3). A legal finish requires the ball fully on the upper deck. For a first-hit mission the reader latches success at the first qualifying arrival, or immediately if the start qualifies. After that, permit only a score-free settlement into that upper station with no further downward passage. The ascent in §3 always supplies such a finish. For a mission allowing later arrival, continue scoring until a legal stop is declared.

This convention preserves finite walks, including repeated visits and arbitrarily long records. It does not equate balls with abstract states during a half-finished transfer. Track the pending row and entry port until the return.

## 2. A two-deck incidence construction

The loopless routing pattern matches [Biedl, Johansen, Shermer and Wood, *Orthogonal Drawings with Few Layers*, §4, p. 304, Theorem 2 and Figure 6](https://users.monash.edu.au/~davidwo/papers/BJSW-GD01.pdf#page=8) (GD 2001, published 2002). In their $m\times n\times2$ drawing, each vertex occupies a segment in one layer. Each edge runs through two vertical connectors and its own transverse segment in the other layer. We exchange the horizontal axes, put the vertices on top and extend each edge row across the whole board. The extensions are quiet dead ends. The spare row and twin columns below accommodate self-loops, excluded from their graph model.

Number the edges $1,\ldots,m$ and give each its own lower row. List the vertices in any order. Give each vertex one upper column. A vertex with one or more self-loops gets **one additional adjacent column**, shared by all its loops. Write $\ell$ for the number of such vertices and $c=n+\ell$ for the number of columns.

In coordinates measured from the first column and a spare row at the near end, let $P$ be the pitch and $a$ the channel half-width. The following centerlines are thickened by $a$ in each coordinate to make rectangular passages. Cap the resulting layers. Only intended intersections on the same deck communicate.

| Part | Rule |
|---|---|
| Upper station channels | For column $i=0,\ldots,c-1$, use $x=iP$, $0\le y\le mP$. Join twin columns at $y=0$ by a short transverse channel. No other station shares that bridge. |
| Lower edge channels | For row $j=1,\ldots,m$, use $y=jP$, $0\le x\le(c-1)P$. Rows remain mutually separate. |
| Port sheet | At row $j$ assigned to $(v,w)$, open one square of side $2a$ in the first column of $v$ and one in the last column of $w$. Leave every other intersection solid. |
| Reader | Mark which end of each row leads to port 0. Identify station columns, start and goals. The legend supplies human names and output words. |

The first and last conventions ensure a loop has two distinct openings. The extra column is part of the same station because of the bridge. Repeated edges use different rows. An isolated vertex is physically isolated. For $m=0$ the top chambers alone suffice.

**Example.** Take vertices S, U, G, a loop on U, two distinct edges from S to U and an edge from U to G. Dots denote solid material on the port sheet. Digits identify the two ports of a row.

    columns      S   U   U   G
    near end         +---+        upper bridge only
    row 1        0   .   1   .    S ↔ U
    row 2        0   .   1   .    S ↔ U
    row 3        .   0   1   .    U ↔ U
    row 4        .   0   .   1    U ↔ G

Using row 1 then row 4 requires a quiet move between U's columns. Returning through row 3's opposite port is a real event even though the station is still U. A reader that remembers only the last vertex would erase that loop.

## 3. Projection and lifting theorem

Assume one rigid sphere of radius $r$, $P>2a$, $a>r>0$, a positive sheet thickness $t$, and fixed, aligned decks each $2a$ high. Assume the outer walls prevent departure, and that any service openings satisfy the retention test below. The motion class consists of continuous collision-free ball trajectories with controllable stopping. Force, friction, autonomous rolling, lift-off of the cover and inertial timing are outside this theorem.

**Theorem.** From a centered start, the set of completed directed row records at upper stations is exactly the set of walks of $G$ from $q_0$, with the same endpoint. There is a centered lift with clearance at least $a-r$ from the permanent housing. Consequently any goal and score computed solely from those records and stations transfer exactly.

**Reader.** Put the sheet between $z=-t/2$ and $z=t/2$ and choose $s=t/4$. Remember the last flank reached, initialized to $+s$ at the upper start, a pending entry port, initially empty, and any terminal flag. A visit by the center to the opposite flank changes the remembered flank. Repeated touches of the remembered flank do nothing. On reaching $-s$ from $+s$, save the port. On reaching $+s$ from $-s$, compare the exit with the saved port and clear the pending entry. The mission may then update its own record and terminal flag.

**No shortcut.** Between the last touch of one flank and first arrival at the other, the center stays in a single square port. The ports are separated by positive solid gaps. Above the band, it can reach only the columns of the current station and their port stubs. Below the band, it can reach only the row entered and its two port stubs. This follows by looking just at the center point in the channel void. The full sphere can restrict the motion further.

Passages alternate down and up. The next upward passage must use either the entry port or its mate. Discard the first case. The second case is precisely the directed row event. This reasoning includes simultaneous motion in three coordinates, tangencies and partial approaches. Reversing within a strip does not produce a passage. On a compact time interval, uniform continuity bounds the number of full traversals since every traversal changes $z$ by $2s>0$. The record is finite without assuming differentiability.

**Every walk lifts.** Use the center of the first column at $y=0$ on the upper midplane as each station's canonical pose. Go along the bridge if necessary, then along the column to the selected row. Descend on the vertical axis of that port to the lower midplane. Travel along the row to its mate, ascend and return to the destination's canonical pose. Every point of this polyline has a cube of half-width $a$ inside the closed channel envelope. This holds across a turn or a layer interface because the adjacent channels and port contain the same square cross-section there. A radius-$r$ sphere fits with the stated spare distance. Concatenate the strokes. At most seven straight strokes suffice for a centered dart, counting the two optional bridge strokes.

**A stronger restart check.** At an upward arrival flank the sphere's equatorial disk lies in the port square. Its center is within $a-r$ of each coordinate of the square's center. The whole straight vertical prism over that square continues between the two deck midplanes, with room for the sphere above and below. Center the sphere laterally within the square and raise it to the upper midplane. This requires no extra passage. After a quiet deviation, the player can retrace the deviation to that arrival. This is why independent witnesses for adjacent edges can actually be joined. No such conclusion follows if returning an unsuccessful attempt costs a life or engages a pawl.

## 4. Hand access and finite-width retention

The [channel generator](../../maker/channel.js) uses five separate layers, in order from the lower side. They are a slotted cover, the row deck, the port sheet, the station deck and another slotted cover. For the nominal designs inspected here, let $d=2r$ be the ball diameter in mm.

| Parameter | Nominal value | Consequence |
|---|---|---|
| $d$ | 5, 6 or 8 | The smallest radius is 2.5. |
| $a=(d+1)/2$ | 3, 3.5 or 4.5 | Centered clearance is 0.5 per side. |
| $P=d+4$ | 9, 10 or 12 | $P-2a=3$ between neighboring channels. |
| Sheet and covers | $t=2.4$, each cover 1.6 | Strip flanks at $\pm0.6$ in the sheet. |
| Slit half-width $b$ | 1.2 | The access slit is narrower than the bead. |
| Margin $f$ | 5.6 | Keep registration keys and legend marks isolated from channels and slits. |

The lower-left key cuts a $2\times3$ mm rectangle from each plate. The start and goal marks on the station cover and the direction marks on the row cover run 2 mm inward from the rim. Each feature leaves at least $5.6-2=3.6$ mm of solid material along one axis before the nearest channel or slit.

A slit follows each lane and each twin bridge. Checking $2b<d$ alone can miss an escape at a junction. Here even the intersection of two perpendicular slits is safe. Extend every slot to an infinite strip for an upper bound on the opening. From any point in their union one can leave all vertical strips by changing $x$ by at most $b+\epsilon$, and all horizontal ones by changing $y$ by at most $b+\epsilon$. The parallel strips have positive gaps. The new point is outside the union within distance $\sqrt2(b+\epsilon)$. Because $\sqrt2 b<r$, a radius-$r$ disk cannot fit at the cover plane, even at the cross. The isolated marker cuts and exterior cannot help a connected equatorial disk span a solid gap. A missing cover, large seam, widened cross or flexible walls invalidate this check.

**A hand-operated kinematic witness.** The slits extend a distance $a$ past the end-cell centers. A straight stylus of radius $\delta$ with $0<\delta< b$ and $2\delta<a-r$ can reach the equator of the sphere from the nearer face. Place its shaft a distance $r+\delta$ behind the center along the intended stroke. Its side touches the sphere, leaving the rest of the shaft within the service slit and channel. Advance the stylus along the slit, using the opposite side of the sphere for the reverse direction. Even at an endpoint the far edge of the shaft reaches only $r+2\delta<a$ past the center. During vertical strokes a centered flat-ended stylus can push down through the upper slit or up through the lower one. Retract and switch tools at centered stops. For the nominal dimensions $\delta=0.2$ satisfies these geometric inequalities. A practical tool still needs adequate stiffness, safe handling and controllable contact.

**Practical access.** At $\delta=0.2$ the transverse slit allowance is $b-\delta=1.0$ mm. At an end cell the axial allowance for side pushing is only $a-r-2\delta=0.10$ mm. For a vertical push to the opposite midplane, the shaft must reach from the outer cover surface to the near tangent of the ball. This requires a free length of at least $1.6+t+3a-r$, respectively 10.5, 11.5 or 13.5 mm. Allow extra length for the handle and test stiffness. Opaque material can hide the $\pm0.6$ mm flanks. An exact human count of arbitrary partial strokes needs its own visibility test or an instrumented reader.

This gives collision-free positions of the tool and ball along an intended motion. It does not prove that rolling friction, gravity and a human hand track it exactly. A ball that must roll to the next stop on every tilt has a different transition graph. Prevent axial separation of the plates during play. Test the required hold and reset before claiming a physical lock.

**Tolerance checks.** For an upper witness subtract ball oversize, inward wall error, layer registration error and steering error from 0.5 mm. For the lower obstruction verify positive remaining walls, separator thickness and the cap test with enlarged slits and the smallest allowed bead. Recheck every seam and end mark. The two margins have different purposes, as in [rigid motion](../background/motion.md). The nominal dimensions are proposals, not calibrated performance.

## 5. Size and a simple manufacturing-independent check

The channel description uses $c$ longitudinal slots, $\ell$ bridges, $m$ rows and $2m$ ports, plus cover cuts and indices. With name lookup and a pass marking loop vertices this takes $O(n+m)$ geometry records and construction operations, apart from label text. The rectangular footprint has dimensions

$$
2(f+a)+(c-1)P \quad\text{by}\quad 2(f+a)+mP .
$$

For fixed dimensions, depth is constant and area is $O(n(m+1))$. Unit-thickness sheet material, triangulation, routing excess and puzzle difficulty are different measures. A generator that explicitly traverses the rectangle arrangement can cost more than the compact geometric specification. For the centered stroke described above, travel per dart is at most $P(2m+c+1)+2(t+2a)$. The extra terms include the optional bridges and both vertical transfers. Thus scoring one dart is an event convention.

One can recover the incidence table from the cuts. Group the upper lanes using only the bridges at row zero. For every lower row read exactly two sheet holes, then map the ordered holes to those upper groups. Check all other crossings remain solid. The directional end mark identifies port 0. A separate legend still supplies the names. This test can find a mirrored sheet, missing via or accidental connection even when the corresponding mathematical input passes graph tests.

**Implemented scope.** The [generator](../../maker/channel.js) accepts 1–16 vertices and 0–24 rows, marks one start and one goal, and charges one per completed row traversal in either direction. **Reach** minimizes crossings to the goal. **Every row** also requires traversing each row at least once, so visiting the goal early is legal. The theorem allows larger boards, multiple goals and additional scoring rules. The directed construction in §7 would require its own layered input, scoring reader and budget check.

## 6. What a passive route can and cannot command

- With visible states and at most one incident port carrying each command at that state, a player can select the corresponding port, complete its traversal and receive the prescribed output. There may be several quiet strokes behind one command. For omitted commands, specify whether attempts are forbidden or yield an observable failure.
- With duplicate command labels, allowing the player to choose the port implements **player choice**. It does not implement a hidden coin toss or an adversary choosing the outcome. A printed label reporting a two-letter word at completion does not allow an intervening reaction after its first letter.
- Slits expose positions. A hidden-state observer who hears only the labels can be weaker than the player who feels the ball or sees the available ports. The board preserves event scores for the stated observer. It does not generally preserve strategies, information costs, wear, travel, exact physical route counts or elapsed time. See [information and strategy counterexamples](../background/universal_limits.md).
- **Necessity of reverse transitions.** Suppose legal geometric paths can be reversed, membership in a station is independent of history, a traversal has its reverse traversal, and neither endpoint terminates play. Reversing a realizing path from station $u$ to $v$ realizes a path from $v$ to $u$. Hence a single one-way transition with no reverse cannot be realized at that interface. This gives a characterization for finite port graphs with paired reverse darts. Direction-sensitive scoring, declaring a terminal goal, an irreversible mechanism and restricting input commands each change a hypothesis.

## 7. Directed puzzles using a symmetric price

[Nanongkai and Scquizzato, *Equivalence classes and conditional hardness in massively parallel computations*, §4.2, Lemma 5, first reduction](https://link.springer.com/article/10.1007/s00446-021-00418-2) (2022) already encode directed reachability on $N$ vertices by an undirected graph of adjacent layers. Their construction allows waiting at every vertex and asks for length $N-1$ from the first to the last layer. Here we retain individual edge identities, pad only after first arrival, and bound a symmetric weighted score so that the accepted records have a unique interpretation.

**Construction.** Let a finite directed system have a start, goals, distinguishable directed edges and integer costs $0\le w\le W$. Stop on first hitting a goal. Choose a horizon $H\ge1$. Make layers $0,\ldots,H$ of the states and start at layer 0. For each $j<H$ replace each non-goal transition $u\to v$ by an **undirected** edge from $(u,j)$ to $(v,j+1)$. From a goal copy add only a padding edge to its own next copy. Use zero input weight for padding. Only goals on layer $H$ finish the board.

Put the same traversal price on both directions of each physical row,

$$
K+w,\qquad K=\lfloor HW/2\rfloor+1.
$$

Accept a board solution only if its cost is at most $H(K+W)$. Charge every completed row, including movement back through a previously used row. Same-port retreats stay quiet.

**Theorem.** Qualifying board row records correspond bijectively to directed first-hit edge records of at most $H$ steps. The board price is exactly $HK$ plus the input cost.

**Proof.** Every directed first-hit solution has a unique padding suffix. Its board cost is at most $HK+HW$. Conversely, if a board finish uses $b$ backward traversals, it uses $H+b$ forward ones because each row changes the layer by one. For $b>0$ its cost is at least $(H+2)K>HK+HW$. Thus a qualifying route has no backward traversal. Deleting its unique trailing padding yields precisely a directed first-hit solution. The result counts edge records before any many-to-one relabeling. ∎

For $N\ge2$ states take $H=N-1$ to preserve solvability and the optimum without computing the directed distances first. A minimum-cost route can be made simple by deleting nonnegative cycles. A reachable zero-cost cycle can nevertheless create arbitrarily long optimal records, so this choice need not preserve **all** optimal words. When $N=1$ test the initial state directly. If acceptance depends on history, include that history in the states before applying the finite bound.

This takes $(H+1)N$ stations and $H(M+g)$ rows for $M$ non-goal arcs and $g$ goals. The price has logarithmic representation length in $2+HW$. A physical alternative is to replace each price-$k$ row by a private chain of $k$ unit rows. This preserves the minimum by contracting completed chains and dropping excursions that turn back. It can add extraneous short detours below the threshold, so it does **not** preserve the record bijection. Its size also scales with the numerical prices.

**Sharp universal bound.** For this pricing rule and cap, $2K>HW$ is necessary for a guarantee over all input graphs. Take start S, sink P, another vertex Q, goal G, and only the arcs S→P, Q→P and Q→G at zero cost. Add a weight-$W$ loop at the unreachable Q if the upper bound must be attained. No directed solution exists. For every $H\ge1$ the reversible board permits S₀→P₁→Q₀→G₁ followed by $H-1$ padding moves. The second traversal goes backward. This false solution qualifies whenever $(H+2)K\le H(K+W)$, equivalently $2K\le HW$, including equality. Thus $\lfloor HW/2\rfloor+1$ is the least positive integer base with the universal guarantee. Individual boards may permit smaller values. The unpriced physical route still exists.

## 8. Exhaustive checks on small directed tables

An in-memory research check compared two procedures. One enumerated all directed edge records recursively until the first goal or the horizon, accumulating their input-cost histogram. The other materialized both directions of the layered edges and propagated counts from the start in increasing **board price**, with the final-layer goal absorbing. All prices are strictly positive. Subtract $HK$ from each qualifying price before comparing the entire histogram. An unweighted connectivity pass independently tested what happens if the price cap is ignored.

The start is state 0 and the only goal is the last state. Each allowed ordered pair from a non-goal independently has one of three choices, absent, weight 0 or weight 1. Take $W=1$ throughout. For the four-state class there are $3^{3\cdot3}=19,683$ tables without loops. For the three-state class there are $3^{2\cdot3}=729$ with loops.

| States | Loops | $H$ | $K$ | Directed records | Qualifying board records | Tables with different histograms | False yes answers |
|---|---|---:|---:|---:|---:|---:|---:|
| 3 | Allowed | 3 | 2 | 2,106 | 2,106 | 0 | 0 |
| 4 | Excluded | 2 | 2 | 30,618 | 30,618 | 0 | 0 |
| 4 | Excluded | 3 | 2 | 53,946 | 53,946 | 0 | 0 |
| 4 | Excluded | 2 | 1 | 30,618 | 69,012 | 9,843 | 66 |
| 4 | Excluded | 3 | 1 | 53,946 | 290,628 | 17,309 | 86 |

At four states and $H=3$, 1,593 tables had no directed solution. Ignoring price made 176 of those tables look solvable on the reversible board. An independent check using directed cost polynomials, bounded recursive walks on the board and disjoint-set connectivity reproduced all five rows and these two counts. The whole-histogram comparison also detects extra routes in tables that still give the right yes/no answer. The counts check the graph construction and score. They provide no evidence about print accuracy or the difficulty of handling a real sphere.

## 9. Relation to prior work

The closest precedents are [the two-layer graph drawing in §2](https://users.monash.edu.au/~davidwo/papers/BJSW-GD01.pdf#page=8) and [the undirected shortest-path reduction in §7](https://link.springer.com/article/10.1007/s00446-021-00418-2). Both supply substantial parts of the construction. Related approaches illuminate other aspects of the puzzle.

- [Demaine, Grosof, Lynch and Rudoy](https://erikdemaine.org/papers/Toggles_FUN2018/) model traversal gadgets with ports, local states and permitted moves. Here a single ball encodes an explicitly enumerated global state. Expanding an implicit puzzle with many interacting parts can therefore take exponential space.
- A [two-sided marble maze with openings between faces](https://patents.google.com/patent/US8011662B2/en) is a clear mechanical precedent. The horizontal and vertical wiring analogy also appears in the introduction to [Berkeley's two-layer channel-routing report](https://digicoll.lib.berkeley.edu/record/137426/files/ERL-m-81-95.pdf#page=4). Insulated crossings and selected vias are established ideas.
- [Sitaker's sheet-cut state machine](https://dercuano.github.io/notes/planar-state-machine.html) explores an input-driven lookup mechanism. A selectable path in this board is weaker than a prescribed input that automatically carries out a transition.
- [Köhler, Möhring and Skutella](https://page.math.tu-berlin.de/~skutella/KoehlerMoehringSkutella-final.pdf#page=6) describe classical time-expanded networks and waiting arcs. Here the layers are made reversible and the symmetric price gap excludes every backward traversal from qualifying records.

The puzzle-specific work combines shared loop bridges, extended rows, ball and tool clearances, retention, a reader with a projection and lift proof, and a sharp price bound for bounded first-hit records. These results do not establish historical priority.

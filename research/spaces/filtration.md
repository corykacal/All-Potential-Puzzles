# Programming how physical solutions change when a budget grows

Two reversible puzzles have a circle of solutions at cost eight and a circle at cost ten. In one puzzle a lap of the original solutions goes twice around the second circle. In the other, the same lap can shrink to a point. The two puzzles even agree on the number of gate faces at every size and the counts involving each individual handle.

The [compiler](../../lab/filtration.py) generates these puzzles and a much larger family. It takes a finite diagram of simplicial maps. The output is a **single reversible mechanism** in which the spaces of all affordable timed plays and the inclusions as the limits grow realize that diagram up to homotopy. Several travel limits can be imposed at once. The class of inputs, the bounded price range and the physical assumptions matter.

## The rail and the gate

Move a rail $q$ from 0 to 3, starting and ending with every handle $z_i$ down. The handles are nonnegative and their sum is at most one. Inside $1<q<2$ the sum must be exactly one and the positive handles must form an allowed set. At the two boundary readings the outer rules apply. Call the resulting closed set of allowed handle combinations in the gate $Z$. Our compiler uses only pairwise incompatibilities there.

Consider continuous timed motions on $[0,1]$ in the uniform topology. Pauses, simultaneous moves, full reversals, partially raised handles and failed attempts are legal. For resource $j$ charge

$$
E_j=P_j\operatorname{Var}(q)+\sum_i c_{ij}\operatorname{Var}(z_i),
\qquad P_j>0,\quad c_{ij}>0 .
$$

For limits $B_j=3P_j+2A_j$ define $Y_A=\{u\in Z:\sum_i c_{ij}u_i\le A_j\ \text{for all }j\}$. Each $u\in Y_A$ gives a canonical play. Raise the handles linearly to $u$ at the left end, carry them through at constant settings, then lower them at the right end. Give the three stages equal time.

**Gate theorem.** Let $m_j$ be any lower bound on the $j$-price of a gate setting. Suppose $A_j-m_j<P_j$ for at least one resource. The inclusion of the canonical plays is a homotopy equivalence onto the space of **all** plays obeying the limits. On this range the equivalences commute with increasing any combination of the limits. The same proof works for any closed $Z$ in the nonnegative outer simplex, or for another convex outer region containing zero and $Z$ in the nonnegative orthant.

### How to cut a path with multiple attempts

Any complete motion reaches a gate setting. It spends at least $2m_j$ on handle travel. The largest backward drop of $q$ is therefore

$$
D=\max_{s\le t}(q(s)-q(t))
\le (\operatorname{Var}(q)-3)/2
\le (A_j-m_j)/P_j <1 .
$$

Define $F(t)=\max_{s\le t}q(s)$ and $G(t)=\min_{s\ge t}q(s)$. Both are continuous and nondecreasing. Then $F-G\le D$ and the equation

$$
F(T)+G(T)+(1-D)(T-1/2)=3
$$

has a unique solution strictly between zero and one. The left side increases strictly, and all extrema vary continuously in uniform distance. Hence $T$ varies continuously too, by uniqueness and compactness. At $T$, the bound on $F-G$ and the equation give $G(T)>1$ and $F(T)<2$. In particular $u=z(T)$ is legal in the gate. Since each handle goes from zero through $u_i$ and back to zero, $u\in Y_A$. This map returns the original label on every canonical play.

**Deformation.** Reschedule the prefix through $T$ into the first third of the time, insert a middle pause and use the last third for the suffix. Interpolate the old and new clocks to do this continuously at unchanged cost. During a second homotopy, at parameter $s$ do the following.

1. On the prefix multiply $q$ by $1-s$. On the suffix replace it by $(1-s)q+3s$. Keep the handles unchanged on both.
2. Across the pause join the two new rail endpoints linearly, holding $u$.

The prefix had never reached 2. Moving it left can only remove gate restrictions. The suffix always stayed above 1, so moving it right has the same property. The new rail variation equals $(1-s)\operatorname{Var}(q)+3s$. No handle variation changes. At $s=1$ each outer third stays entirely at a rail endpoint. Linearly interpolate its handle path to the corresponding straight segment. Convexity keeps it legal and the triangle inequality prevents any coordinate variation from increasing. This reaches the canonical play for $u$.

No time of first contact has to vary continuously. All these formulas work on every admitted limit simultaneously. At $D=1$ there can be a completed return across the entire gate, so the proof cannot assume the same cut.

## The finite diagram theorem

Choose finitely many distinct grades $g\in\mathbb N^r$, ordered coordinatewise. At each grade supply a finite simplicial complex $K_g$. For comparable grades give simplicial maps $f_{gh}:K_g\to K_h$ preserving identities and compositions exactly. Vertices may merge. Empty early levels are permitted. The program checks the input, deriving omitted compositions.

**Claim.** There is a rail as above whose affordable path diagram at the indicated grades is connected to the given diagram by commuting maps that are homotopy equivalences at every grade. This is stronger than agreeing on homology, or just assigning the right type separately at each limit.

**Controls.** Make one handle $(g,\sigma)$ per nonempty face of $K_g$. Put

$$
(g,\sigma)\preceq(h,\tau)
\iff g\le h\ \text{and}\ f_{gh}(\sigma)\subseteq\tau.
$$

The order is transitive by the composition rule. Forbid each incomparable pair in the gate. Its allowed settings form the order complex of the resulting poset, with barycentric weights given by $z$. This is the finite poset construction used in [station covers](atlas_cover.md#prescribing-the-maps-as-well-as-the-spaces).

**Prices.** Put $M_j=\max_g g_j$, $P_j=M_j+1$, and give handle $(g,\sigma)$ price $c_{ij}=1+g_j$. At threshold $b$ use $A_j=1+b_j$. For every $0\le b_j\le M_j$, even between listed grades, $m_j=1$ suffices for the gate theorem.

**Trimming.** At any admitted gate setting the positive handles lie in a chain. The smallest has grade below or equal to $b$ because it is no more expensive in any coordinate than the weighted average. Keep the initial subchain with grades at most $b$ and renormalize. This cannot raise any price, since every deleted handle is at least as expensive in each coordinate as every retained handle. Linear interpolation is a deformation retraction onto the lower order complex $D_b$. Its inclusion into affordable gate settings is natural as bounds increase. This is why the construction avoids false solutions obtained by averaging two incomparable prices.

**Recovering the maps.** At an input grade $b$ project each handle of $D_b$ to $f_{gb}(\sigma)$ in the nonempty face poset of $K_b$. This is order-preserving. The section uses handles at $b$. Projection after section is the identity. In the other order each handle is below its image. The resulting order maps are homotopic by triangulating each chain times an interval, using the old map up to the split vertex and the new one from that vertex onward. The projections commute exactly with increasing $b$ by the assumed identities.

This compares the path diagram to the barycentric subdivisions of the inputs. For completeness, when a simplicial map merges vertices, the usual linear barycenter identification need not commute with that map. There is a natural comparison by **last vertices** after imposing compatible orders, but these orders are not part of our input. The following construction instead works for every input here.

For each complex use the auxiliary space of pairs $(x,y)$ where $y$ is a point of its order complex of faces and $x$ belongs to the largest positive face in the chain of $y$. Projecting to $y$ has a continuous section using the usual geometric barycentric subdivision homeomorphism. The straight interpolation of $x$ to that section stays inside the indicated face. Thus this projection is a homotopy equivalence. Projecting to $x$ composed with that section is a homeomorphism, so the second projection is also a homotopy equivalence. A simplicial map acts on both entries. Its image of the largest positive face is still the largest positive face after equal image faces merge. Both projections are therefore natural, giving the required zigzag without any choice of order on vertices.

## The lap challenge

Run `python -B lab/filtration.py --turns ++` and `python -B lab/filtration.py --turns +-`. Add `--show model` for the priced handles and permitted pairs. With $r$ signs the low circle has $3r$ vertices. Send each consecutive three-edge arc around the higher triangle in the indicated direction, starting and ending at vertex 0. There are two grades, zero and one. Total budgets are eight and ten.

A hand version uses cards for the handles and an edge loop as a record of a family of plays. Place each low-vertex card followed by the low-edge card leading to the next vertex. Close the loop. A legal edit removes a backtrack or replaces one edge by the other two edges of a triangle of pairwise compatible cards, in either direction. Consecutive copies of a card may be suppressed. At budget eight only low cards are available. At ten use both levels. Can you shrink the record to one card?

**Answer.** At ten push the loop up by the order comparison above. For each comparable pair of low cards the two cards and their respective upper images form a triangulated strip, including collapsed edges when images coincide. Sliding across those triangles realizes the comparison with the stated edits. The upper result runs around a subdivided triangle with signed winding equal to the sum of signs. Cancel opposite laps. A nonzero winding cannot disappear even allowing arbitrary continuous affordable plays, by the diagram theorem. At eight the original lap never contracts.

Each of the $r$ arcs visits all three target vertices and all three target edges once, regardless of direction. Every low-vertex handle is below one high vertex and its two incident edges. Each low-edge handle is below one high edge. Thus even the number of chains containing each particular handle, grouped by the ordered list of grades, is unchanged by flipping signs. For example each high vertex receives $r$ low vertices and each high edge receives $r$ low edges and $2r$ low vertices. The two possible mixed triangle shapes are a low vertex below a low edge and its upper edge, or a low vertex below its upper vertex and an incident upper edge. These descriptions fix every single-handle count. There are $6r+6$ vertices, $18r+6$ edges and $12r$ triangles at the higher budget. The signs still yield $\lfloor r/2\rfloor+1$ distinct absolute winding numbers. The count statement concerns incidence reports, not arbitrary timing sensors.

## Try two travel limits

Run `python -B lab/filtration.py --example square`. Two separate resources have limits eight or ten. At $(8,8)$ four point families are separate. Relax the first limit and the first and third join, as do the second and fourth. Relax only the second limit and neighboring pairs join instead. Relax both and every play is in one contractible family. The [tests](../../lab/test_filtration.py) check all four partitions, 62 signed lap words, individual handle reports, quarter-grid trimming, nonsimplicial maps and a deliberately inconsistent square.

The switch `--show input` prints the input format. Each level is a grade followed by generating simplices. Each arrow gives source grade, target grade and images in source vertex order. Local vertex numbers start at zero. Feed the resulting JSON to `python -B lab/filtration.py --stdin --show model`. The cost of listing every nonempty face can grow exponentially in the largest simplex, and the pair table can be quadratic in the face count.

## What Lean checks

[FilteredDiagram.lean](../../proofs/FilteredDiagram.lean) proves that the projection commutes with increases, is a retraction of the level section and gives the chain comparisons needed for the prism argument. It also proves finite price and trimming statements, including a positive binary encoding of a finite order. The [dependency check](../../lab/check_station.py) audits every theorem in the file. The continuous path cut, the homotopies on realizations and the linkage interpretation are mathematical arguments outside this formalization.

## Physical interpretation and prior work

For a polynomial gate introduce the unique auxiliary value $d=\max(0,1-(2q-3)^2)$ by requiring $d\ge0$, $d\ge 1-(2q-3)^2$ and equality in at least one bound via their product of slacks. Require $d(1-\sum z_i)=0$ and $d z_i z_j=0$ on forbidden pairs, with the outer simplex and rail bounds throughout. [King, Theorem 1.2](https://arxiv.org/pdf/math/9811138#page=3) gives an ideal cabled realization with deterministic auxiliary positions as in the [earlier physical transfer](../universal/universal_realization.md#exact-visible-schedules-through-ideal-cables). The score charges the rail and every label handle, with no charge for internal joints. Forces, thickness, speed and hardware performance have not been established.

[Blumberg and Lesnick, Propositions 5.4–5.8](https://arxiv.org/pdf/1705.01690#page=22) relate diagrams to sublevel filtrations. [Kerber and Schreiber](https://arxiv.org/pdf/1701.02208#page=8) convert towers with simplicial maps to filtrations using comparisons up to homotopy. These precedents matter. The particular claim here is an explicit reversible control system, positive coordinate prices, a bounded range of simultaneous resource limits, and an argument covering the entire space of timed trajectories. Historical priority is unestablished.

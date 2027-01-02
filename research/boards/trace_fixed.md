# The second branch makes signed trace matching PSPACE-complete

**For every fixed integer $b\ge2$, deciding whether width $b$ suffices is PSPACE-complete.** This holds for two total forward buttons, one a permutation, with a single display color. All reference states can have different signed languages. The result holds both without a seat limit and at most twice the reference size. The permutation can be required to use just one branch.

Two further restrictions are possible, separately.

* We can insist that the input already fits width $b$ **except for one arrival at one seat**, and ask whether any kit fits width $b$ with at most the original number of seats. Here some reference states have identical signed languages.
* With a two-color display we can require **pairwise distinction by forward words** while keeping the two total buttons. This second reduction uses a width given as part of the input.

These answer the two questions left in [Two total buttons](trace_binary.md#replays-and-limits) individually. [The two conditions together](trace_distinct.md) now give hardness at every fixed width from six onward. Widths two through five remain open here.

## What the player observes

Use the [signed trace compiler](branch_back.md#exact-signed-trace-compiler). All seats are reachable from the start by forward moves. Each button has exactly one working branch at each seat. Each branch is injective on its domain and can be reversed. A move costs one step. Reversing the actual branches resets any walk. The player sees colors and signed button names. The design goal is to reproduce all and only the finite traces from the reference start, with branch numbers hidden. Width bounds arrivals per button at any one seat, since we can number arrivals independently there.

A forward prefix has a unique endpoint, so the trace language of each kit seat must equal that of the corresponding reference state. Every reference language occurs. At each seat, for each inverse button, the union of the arriving sources' languages must be the required union. Conversely a projection preserving forward moves and colors with these local unions gives exact trace equality by induction. We use the [polynomial space bound](../travel/trace_price.md#polynomial-space-without-listing-covers).

Width one with total forward buttons is easy. The kit buttons would be permutations, allowing every inverse after every forward prefix. Hence every reference state must have at least one predecessor per button and finiteness forces permutations there too. Conversely the reference then works. With one color a single seat suffices in that case.

## Many starts behind one inverse path

Start from intersection emptiness for inverse finite automata on two positive generators, PSPACE-complete by [Birget and Margolis, Theorem 3.1](https://arxiv.org/pdf/math/0701264#page=7). Each positive generator is a partial injection and its negative is its inverse. Acceptance requires a complete walk ending in a final state. Make disjoint copies of input machines, repeating machines if necessary so the number of starts $V_i$ is $2^\ell$ for some $\ell\ge1$. This costs at most a factor two.

The previous reduction put every machine start directly at the critical return. Instead we put them at the **leaves** of a complete binary tree. Only the root $R$ is a direct predecessor. A single repeated inverse command reaches all leaves.

First use named total columns with one color. All unspecified entries go to $G$, which fixes itself on every column and therefore offers every signed suffix. Include a guard $Q$ sending everything to $G$. Only $G$ permits $Q^{-1}$.

1. Direct the tree toward $R$ by column $Z$. In parallel give each of two special states $U_j$ its own $Z$ path of length $\ell$ ending at $S_j$, for $j=0,1$. Start at $U_0$. Column $P$ exchanges the two $U_j$ and fixes every other state.
2. For each defined generator step $x\xrightarrow{a}y$, create a separate junction reached by $L_a$ from $x$ and $R_a$ from $y$. Missing half-edges go to $G$. For each $U_j$ and each $a$ make a private junction reached by both columns from $U_j$.
3. Test $C_j$ sends $U_j$ to $G$ and $U_{1-j}$ to a dead state. Both tests send every nonfinal machine state to $G$ and each final machine state to a dead state. Use a separate dead state per source that needs one. Its own unspecified entries still go to $G$.
4. Column $H$ sends $R,S_0,S_1$ and $b-2$ extra states to a target $T$. These are its only arrivals there.
5. Give each nonuniversal state $x$ its own access column from $T$ to $x$, **except** the two special paths (including their ends) and their private junctions. Include $T$ itself and all dead states among the accessible targets.

All states are reachable. The access inverses distinguish the marked targets, and $Q^{-1}$ detects $G$. On the special paths the maximum number of consecutive inverse $Z$ steps detects distance from the leaf. Descend and test $C_jQ^{-1}$ to distinguish the two sides. A private junction admits $L_a^{-1}$ for just its own generator, followed by the same side test. This separates every signed language.

## The singleton cover test

Write $L_x$ for the language from state $x$. We claim
$$
L_{S_j}\subseteq L_R
\quad\Longleftrightarrow\quad
\text{the machine intersection is empty}.
$$

Suppose it is empty. Follow a walk from $S_j$ while it stays on the two special paths and their junctions. No outside arrow enters this region. From $R$ maintain a possible matching walk for **each** machine, following its own branch on every descent and ascent. The permutation $P$ acts trivially on these simulations. At leaf level the possible excursions, ignoring intervening $P^{\pm1}$, are
$$
L_aR_a^{-1},\quad R_aL_a^{-1},\quad L_aL_a^{-1},\quad R_aR_a^{-1}.
$$
They simulate a positive letter, its inverse, or a stay. A missing half-edge sends a simulation to $G$ and wins the whole remaining suffix. Otherwise all machines execute the same signed word. Incomplete excursions also match.

**An ascent need not reset the machines by assumption.** If any current machine state differs from its start, pressing $Z$ there reaches $G$ and the proof is finished. Otherwise they are all back at their starts, so the same branches work again. This handles arbitrary interleaving of partial descents, ascents and repeated visits to leaf level.

An exit via either test at $U_j$ can be matched at a nonfinal machine state, which exists by emptiness, reaching $G$ even if the special test itself reaches a dead state. An $H$ exit at a root reaches $T$ on both sides. All remaining exits from this region reach $G$ in the simulations as well.

Conversely take a common accepted word. Starting at $S_j$ descend by $\ell$ inverse $Z$ steps, use its excursions and finish with $C_jQ^{-1}$. This fails from $R$ because every leaf simulation is legal, forced at each junction, and ends final. It fails from $S_{1-j}$ by the wrong test and from every extra by the first descent. The argument includes the empty accepted word.

Thus even testing whether **one source** $R$ covers the whole return at $T$ when $b=2$ is PSPACE-complete. The signed subset test gives membership.

## Charging for copies

In every kit the inverse $H$ at each $T$ seat must include $R$ and all $b-2$ extras by their individual inverse access tests. The specials have to arrive somewhere, so width $b-1$ fails. With a common word both specials are mandatory at every $T$ by the exclusive traces just proved, forcing $b+1$.

When the intersection is empty, take two copies indexed 0 and 1 of all states except $G$ and the following singletons. Give each special path, its junctions and its dead state only index $j$ on side $j$. Keep the index on each move whenever possible and use the sole copy at singleton targets. Each $T$ gets $R$, all extras and one special as $H$ arrivals. The missing special is covered by $R$. Every other nonuniversal return sees every prescribed source type. A binary tree node has two children, and a singleton dead state receives two access arrows from the two copies of $T$. All other arrivals outside the critical return and $G$ fit width two. Both $T$ copies are reached via their specials. Access and the special paths give all remaining copies.

For the larger width use one copy per nonuniversal state. This has $b+1$ arrivals at $T$ under $H$. We now pay for the potentially large number of arrivals at $G$ in either construction.

### Two buttons and the seat bound

Let $n$ count nonuniversal states, $s$ the singletons in the split construction and $m$ the named columns. Use the [cyclic selector](trace_binary.md#retaining-signed-languages-with-a-cyclic-selector) with a guard, all $m$ columns, another guard and $r$ identities, where
$$
r=\max\left(m+1,\left\lceil (2n-s)(m+2)/s\right\rceil\right),\qquad d=m+2+r .
$$
Button $A$ rotates each block of $d$ phases. Button $B$ applies the selected column without changing phase, except that all phases of $G$ collapse to one state with both loops. Start in phase zero. This reference has $v=nd+1$ states.

Before reaching $G$, both signs of $B$ read exactly the selected signed column. Rotations can spell every table walk and every binary walk decodes by following phases. At $G$ every continuation works. Thus the covers and exclusive tests apply in the $H$ phase. The unique longest cyclic run of available inverse $B$ moves under repeated rotation has length $r$ between the two outer guards, so even phases are distinguishable. The one-color binary reference has pairwise distinct signed languages.

In each kit give every external arrival at $G$ its own seat, with all those seats in one $A$ cycle and individual $B$ loops. The cycle is reachable, permits every signed suffix and needs width two. There are at most $(2n-s)(m+2)\le sr$ such seats since the identities contribute none. The entire kit uses at most $(2n-s)d+sr\le2nd$ seats. This proves the claimed exact alternatives $b$ and $b+1$ in polynomial size.

For the variant with one excess arrival, give the **reference** an $A$ cycle of $nd$ universal seats with $B$ loops instead of one universal state. Place each external arrival on a separate seat, using at most $n(m+2)$ of them. All are reachable and the language is unchanged. Only $T$ at phase $H$ exceeds $b$, by one. The successful kit still fits the new reference size $2nd$. The lower bound depends only on the language and hence still holds.

## Distinguishing all states before using any inverse

This is a separate reduction for an **input width**. For total buttons, containment in one other state's language forces identical forward observations. Instead the sources covering a missing special will share the work. Some copy its ordinary exits, and the machine starts take care of a single critical test.

Use a red display except at one green state $M$. Start at $U_0$. Make a red default state $F$, a target $T$ and a dispatcher $D$. Use the original machines, their starts $V_i$, and the same two specials and private generator junctions as before. There is **no tree**. Use the following table.

* Keep ordinary junctions on defined machine edges. For each generator $a$ make one error junction. Send all missing half-edges of that generator there. One extra nonfinal state $X$ sends both $L_a,R_a$ there for every $a$. Thus after an illegal letter the prescribed inverse can pick $X$, and subsequent excursions can keep picking $X$.
* Add two separate copies of the pair of specials with their junctions. Call these four leaf states the masks. Each has its own $L_a,R_a$ junction as for the corresponding special. Column $P$ exchanges each pair of leaves (including the original specials) and fixes everything else.
* $C_j$ sends $U_j$ and every nonfinal machine state, including $X$, to $M$. Neither test is active on a mask. $E_{aj}$ sends the junction for $a,j$ of the special and those of its two corresponding masks to $M$.
* $H$ sends the two specials, four masks and all $V_i$ to $T$. A dispatcher column sends the two specials, four masks and all machine states including $X$ to $D$. Give each mask and each machine state including $X$ a separate access column from $D$.
* Let $N$ count the states so far. Add $2N$ padding states with individual access columns from $D$ and $H$ to $T$. Add a second default $F'$.
* Give each state $x$ except $M$, the original specials and their own junctions a private column sending $x$ to $M$. This includes the masks and their junctions. **All remaining entries** go to $F$ for the original $N$ states and to $F'$ for padding and $F'$ itself.

All states are forward reachable. The private columns give unique green responses, with the original specials and their junctions distinguished among themselves by $C_j,E_{aj}$. No inverse is needed to tell states apart.

**Coverage.** Before first exit from the original specials and their junctions, both corresponding masks can follow exactly, including changes of side under $P$. They can match every exit except an active leaf test $C_j$. Indeed the $H$, dispatcher and active junction exits match directly. On an exit by a private column, at most one of the two mask simulations gives an unexpected green response, so the other still reaches $F$ as required. All other default exits match too.

For the active $C_j$ exit, instead start from the machine starts. They can all follow the excursions with red observations, ignoring $P^{\pm1}$. If an excursion is illegal, a simulation may enter $X$ as described above. If all are legal and the intersection is empty, some simulation ends nonfinal. In either case one simulation can now reach $M$ and copy any suffix.

Conversely the excursions of a common accepted word followed by $C_j$ with green response distinguish $U_j$ from **every** other $H$ predecessor of $T$. All legal machine simulations are forced to end final, the other special and masks fail the green test, and padding cannot counterfeit it. Each excursion from padding or $F'$ stays among them, since no original source enters $F'$ under either half-edge column.

**Cost.** Take $k$ machines and put $b=k+4+2N+1$. The $b-1$ ordinary $H$ predecessors (starts, masks and padding) are mandatory by their private tests. The same lower bounds follow. With empty intersection double everything except $M,F$ and the two original specials and their junctions. Give those specials and their junctions their own indices as before. Each $T$ and $D$ copy omits one special, covered by the masks and starts. All other returns keep their source types. In particular neither singleton $M,F$ points to a duplicated state. Both copies of $D,T$ are accessible from the specials and their access columns suffice for the remaining copies.

Outside the $H$ return at $T$, at most $2N$ arrivals come from original states per column. Padding and $F'$ stay in their own group except on $H$ from padding and on single-source private tests. Each $F'$ copy gets at most $2N+1$ arrivals per column and a private test adds at most two external arrivals to $M$. This fits $b$. One copy of each state suffices at $b+1$.

**Two total buttons.** With $m$ columns use the same phase construction with two separator identities around the real columns and a run of $m+1$ additional identities. Keep **all** phases at every state. Display red at the separators, green throughout the long identity run and the original color at real columns. This works in the reference and both kits. Rotation alone identifies the phase by the unique longest green run. Original forward distinctions then follow by rotating to real columns and executing the tests. The covers survive because matching table walks have identical colors at every step, so all inserted rotations have matching observations too. Conversely spell each required test at real columns to retain its observed colors. Phase expansion preserves the widths and the factor-two seat bound.

## Reproduce

Run **python -B lab/test_trace_fixed.py**. The [finite checker](../../lab/test_trace_fixed.py) compares inverse-automaton product reachability with signed subset tests on the actual columns. Cases include a triple whose pairwise intersections are all nonempty but whose common intersection is empty. It tests widths two through four, binary expansion, the one-overloaded-seat version, forward distinction in the two-color version and branch counts. It checks the proposed projections and missing inverse continuations from the generated seat maps. These are finite mechanism models. No fabrication, formal proof or historical priority claim is made.

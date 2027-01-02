# Two total buttons and one color suffice

**Deciding signed trace feasibility at an input branch width is PSPACE-complete even with two total forward buttons, one a permutation, and a constant display.** This holds with no seat bound and with at most $2v$ seats on $v$ reference states. The permutation may be restricted to width one in the kit. All reference states in the hard family have distinct signed languages, though every forward word works everywhere. Even testing one proposed cover for a single inverse move is PSPACE-complete.

Use the [signed trace contract](branch_back.md#exact-signed-trace-compiler). The goal is to reproduce exactly the possible finite signed walks from a start seat. Each forward button has one working branch per seat. A branch is a partial injection, costs one step and can be undone from the other end. Its number is hidden. All seats must be reachable by forward moves. The maximum number of incoming arrows of each button at a seat suffices as its width, by numbering arrivals independently.

Polynomial space follows from [the general upper bound](../travel/trace_price.md#polynomial-space-without-listing-covers). For hardness take $k\ge1$ inverse finite automata on two positive generators. Each generator acts by a partial injection, its negative by the inverse. By [Birget and Margolis, Theorem 3.1](https://arxiv.org/pdf/math/0701264#page=7) and closure under complement, emptiness of their common signed language is PSPACE-complete. We construct in polynomial time a threshold $b$ and a reference whose optimum width is $b$ for empty intersection and $b+1$ otherwise.

## Completing the return test

First make a table with many **total** columns. We adapt the [partial command test](../travel/trace_price.md#hiding-an-intersection-test-in-one-return). The main change is to separate two kinds of failed tests so that walking backwards from a failed padding move cannot enter an automaton.

* Take two specials $U_0,U_1$, a dispatcher $S$, a target $T$, a default $F$, and all automaton states kept disjoint, with initial states $V_i$. Start at $U_0$. A column $P$ swaps the specials and fixes everything else.
* For each transition $x\xrightarrow{a}y$ introduce its own junction with $L_a$ from $x$ and $R_a$ from $y$ leading there. Send every missing such half-edge at an automaton state to a universal state $G$. Each $U_j$ has a separate junction for each $a$, reached by both $L_a,R_a$.
* Count all states so far except $G$ as the **core** of size $N$. Add $h=2N$ padding states $W_l$ and a second default $F'$. Set $b=k+h+1$.
* Column $H$ sends the two specials, all $V_i$ and all $W_l$ to $T$, and all other automaton states to $G$. Column $D$ sends both specials and all automaton states to $S$. From $S$ give each automaton state and each $W_l$ a separate access column leading to it.
* Test $C_j$ sends $U_j$ to $G$. Both tests send every nonaccepting automaton state to $G$. Test $E_{aj}$ sends the special junction for $a,j$ to $G$. Both tests for $a$ send all automaton junctions for $a$ to $G$.
* For each state $x$ except $G$, the specials and their own junctions, give $x$ a private column $p_x$ sending it to $G$. Guard $Q$ sends every state to $G$. All columns fix $G$.
* **Every remaining entry** goes to $F$ from the core, and to $F'$ from padding states and $F'$.

All states are forward reachable. In particular a wrong special test reaches $F$, and a test from padding reaches $F'$. Only $G$ allows $Q^{-1}$. Thus $p_xQ^{-1}$ distinguishes $x$ from every other nonuniversal state. Among the remaining specials and special junctions use their respective $C_j$ or $E_{aj}$ followed by $Q^{-1}$. This distinguishes all signed languages.

**If the intersection is empty, each special's language lies in the union of the languages at the $V_i$.** Follow a walk from the special until it first leaves the specials and their junctions. No outside arrows point into this region. Ignore $P^{\pm1}$ in the simulations from the $V_i$ since it fixes the automata and their junctions. The excursions
$$
L_aR_a^{-1},\quad R_aL_a^{-1},\quad L_aL_a^{-1},\quad R_aR_a^{-1}
$$
act respectively by $a$, its inverse or a stay. A missing half-edge takes a simulation to $G$, which can play every continuation. Otherwise all simulations run the same signed word, including any stays. A walk ending at a junction works too.

An exit from a special by its active $C_j$ can be matched at some nonaccepting automaton state by emptiness. An active $E_{aj}$ exit at a junction is matched by the corresponding automaton junction. Exits by $H,D$ from a special give $T,S$ respectively, matched by that same state or $G$. Guard exits always reach $G$. Every remaining exit to $F$ is matched by $F$ or $G$, so the whole suffix works.

**If a common accepted word exists**, play it as the corresponding excursions and append $C_jQ^{-1}$. Among $H$ predecessors of $T$ this works only from $U_j$. The other special reaches $F$ on the test. Automaton simulations from $V_i$ are forced, since each prescribed inverse at a junction has a unique predecessor. They all end accepting and then reach $F$. Padding cannot fake acceptance of this trace. From padding each first half of an excursion reaches $F'$, and the inverse half can only go to padding or $F'$. The final $C_j$ reaches $F'$ even if the common word is empty.

## Retaining signed languages with a cyclic selector

For comparison [Vorel, Lemma 6](https://arxiv.org/pdf/1403.3972#page=10) uses an alphabet selector for forward synchronization. Here an inverse must recover the selected column as well. Let $m$ count the table columns. Keep a cyclic list of length $d=2m+3$ in this order

1. one guard,
2. all $m$ columns, including their own guard,
3. one more guard,
4. $m+1$ identities.

Give each of the $n=3N+1$ nonuniversal states a copy for every phase. Button $A$ increases phase by one cyclically. Button $B$ applies the selected column, retaining phase. Collapse all phases of $G$ into one seat with both loops. Start at phase zero. This gives $v=nd+1$ reachable states.

From any common starting phase, language containment in a union of states is preserved and reflected. A binary signed word specifies a table word by tracking the phase, deleting rotations and identity actions, and reading each other $B^{\pm1}$ as the selected signed column. This is exact up to first reaching $G$, since inverse $B$ arrivals to a nonuniversal state come only from its own phase. At $G$ all suffixes work in both systems. Conversely insert positive rotations to select each signed column of a table word. Hence the preceding covers and exclusive traces still apply, including at the phase of $H$.

Even with one color the phase is observable. From any nonuniversal state probe $A^tB^{-1}$ for $0\le t<d$. Around the cycle both outer guards fail and every identity succeeds. The unique longest run of successes has length $m+1$ and locates the phase. At $G$ every probe succeeds. Together with the within-phase tests this proves pairwise signed distinction.

## Paying exactly one more branch

In any matching kit a forward prefix reaches a unique seat and determines its signed continuation language, so each seat projects to one reference state. The projection is onto and respects forward buttons. For each inverse move at each seat the union of languages of arriving source types must equal the reference union. Conversely these local covers suffice by induction on trace length.

At every $T$ seat in the $H$ phase the $k+h$ types $V_i,W_l$ are mandatory arrivals by their private tests. Both specials have to arrive somewhere, so width $b-1$ is impossible. With a common word the exclusive traces force **both** specials at every such seat, giving the lower bound $b+1$. Testing just the proposed set of $V_i,W_l$ for coverage already decides emptiness.

For width $b+1$ keep one copy of each nonuniversal state at each phase. For width $b$ in the empty case use copies indexed 0 and 1, except that $U_j$ and its own junctions have only index $j$ and $F$ only index 0. Keep indices whenever possible and use the sole copy at a singleton destination. Both copies of $S,T$ are reached from the respective specials, and access columns and junction moves reach all remaining copies. Rotations give all phases.

In the split version each $T$ copy at $H$ and each $S$ copy at $D$ omits one special predecessor, covered by all $V_i$. The default $F$ has every prescribed predecessor type. Every other nonuniversal destination receives every prescribed type too. At $T$ under $H$ the widths are exactly $b+1$ and $b$ respectively. All other nonuniversal arrivals fit. Core sources contribute at most $2N$, and padding and $F'$ only reach their own group outside $H$ and moves to $G$, with at most $h+1$ arrivals per copy there. Core access to padding uses a separate column per state, on which padding itself defaults to $F'$.

In either kit replace $G$ by $3d$ seats in a single $A$ cycle with individual $B$ loops. Distribute the at most $2nd$ incoming external $B$ arrows round-robin. Each seat including its loop has at most
$$
1+\lceil 2n/3\rceil=2N+2\le b
$$
arrivals. Every signed suffix still works, all seats are reached and $A$ remains a permutation. At least three copies per phase were saved relative to doubling every nonuniversal state, so both kits fit $2v$ seats.

## Replays and limits

Run **python -B lab/test_trace_binary.py**. The [checker](../../lab/test_trace_binary.py) builds the two total maps in each of the three graphs, reconstructs inverses and checks forward reachability, size, widths, projections and missing predecessor coverage by signed subset search. It compares against product reachability on 16 one-generator pairs and three two-generator pairs, including an empty accepted word and an inverse-only route to acceptance. This is a finite mechanism model without a fabrication or historical priority claim.

The width grows with the input in this construction. A [binary tree of machine starts](trace_fixed.md#many-starts-behind-one-inverse-path) gives PSPACE-completeness at every fixed width $b\ge2$ with one display color. A [separate two-color construction](trace_fixed.md#distinguishing-all-states-before-using-any-inverse) gives PSPACE-completeness with pairwise forward distinction at an input width. Both keep the two total buttons and the permutation. Requiring fixed width and pairwise forward distinction together remains open here.

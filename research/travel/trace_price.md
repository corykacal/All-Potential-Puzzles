# How hard is the price of watching returns?

**Deciding whether a signed-trace kit fits a given branch width is PSPACE-complete.** This holds both with no seat bound and with at most twice as many seats as reference states. Hardness holds simultaneously for one constant display color, pairwise forward-distinguishable states, one command that is a permutation and a common width for all commands. The hard instances use partial forward functions and a growing alphabet.

The player at a seat has one working forward branch for each enabled button. Each branch is a partial injection and may be followed backwards. A completed move costs one, and reversing the actual branches resets a walk. As in the [signed compiler](../boards/branch_back.md#exact-signed-trace-compiler), hide branch numbers and observe the initial color and all signed command names and resulting colors. Require the same possible finite traces from the start. All reference states and all physical seats must be reachable by forward moves. A constant color still lets an observer ask whether a proposed signed walk exists.

The difficulty already appears in testing **a single proposed set of predecessors** for coverage. Enumerating every possible cover is avoidable. Removing that enumeration does not give a polynomial-time algorithm unless P equals PSPACE.

## Polynomial space without listing covers

Compute the signed types and test proposed unions by paired subset reachability as in the compiler. The graph may have exponentially many nodes but each node takes polynomial space, so reachability and its complement use polynomial space. For example use recursive halving of path lengths up to the number of nodes.

It suffices to guess polynomially many covers. For a fixed command and destination a cover column consists of one count entry and the indicators of its source types, in dimension $d$ at most the state count plus one. In an integer solution minimize the number $r$ of distinct positive columns for that pair while keeping their weighted sum unchanged. If
$$2^r>(r+1)^d,$$
two subsets have the same sum. Cancel their intersection. The count entry makes both remaining sides nonempty. Subtract the smallest multiplicity on one side from every column there and add it on the other side. This removes a positive column while preserving the sum, a contradiction. Thus $r=O(d\log(d+1))$. Covers need not be inclusion-minimal since reserving an unnecessary predecessor is harmless.

Guess these subsets for all pairs and verify their widths and coverage. The remaining integer system in the [compiler](../boards/branch_back.md#exact-signed-trace-compiler) has polynomial size, including the possible unit constraint on the start count. With a binary seat ceiling all counts are bounded by that ceiling. Even without it the [small integer solution bound of Papadimitriou](https://ii.uni.wroc.pl/~aje/WordEq2015/papers/Papadimitriou.pdf) gives a witness with polynomial bit lengths after introducing slack variables. The guesses can be enumerated in polynomial space. This proves the upper bound also with individual button widths.

## Hiding an intersection test in one return

Start with $k$ inverse finite automata on the same two positive letters. A positive letter acts by a partial injection, a negative letter by its inverse. A common accepted word must run to completion in every automaton and end in each accepting set. Deciding that there is **no** such signed word is PSPACE-complete by [Birget and Margolis, Theorem 3.1](https://arxiv.org/pdf/math/0701264#page=7).

Build a single reference with all states the same color. Unspecified commands are disabled. There is a state $G$ where every command is a self-loop, including all auxiliary commands introduced below. Once there, every signed continuation works. The main states are two special states $U_0,U_1$ and one state for every individual automaton state, with the automata kept disjoint. Start at $U_0$. Write $V_i$ for automaton $i$'s initial state.

* A permutation $P$ exchanges the two special states and fixes everything else.
* For each positive letter $a$ introduce buttons $L_a,R_a$. For every defined transition $v\xrightarrow{a}w$ add a private junction with $L_a$ from $v$ and $R_a$ from $w$ leading to it. At each automaton state direct a missing $L_a$ or $R_a$ to $G$. Injectivity of the automaton letter makes the forward buttons deterministic. For each $U_j$ and each $a$ make its own junction to which both buttons lead.
* At $U_j$ test button $C_j$ leads to $G$ and $C_{1-j}$ is disabled. At nonaccepting automaton states both tests lead to $G$. At accepting ones neither works.
* Button $B$ leads from both special states and the $V_i$ to a common target $T$. At every other automaton state it leads to $G$. Button $D$ leads from both special states and all automaton states to a dispatcher $S$.
* From $S$ give each automaton state its own access button leading there. To each state other than $G$, the specials and their own junctions give a unique private button leading to $G$. Also include a button enabled only at $G$.

Thus all states are forward accessible. Private buttons distinguish their sources. The two special states differ on the tests. To distinguish the special junctions by forward words too, add at each special junction for letter $a$ and side $j$ a button $E_{aj}$ to $G$. Enable both $E_{a0},E_{a1}$ to $G$ at every ordinary junction for $a$. These tests can always be matched at an ordinary junction. All states are now forward distinguishable.

**Coverage claim.** If the intersection is empty, every trace of either special state is a trace of at least one $V_i$. Before exiting, a trace stays among the specials and their junctions. Ignore $P$ and its inverse for simulation, since each acts trivially in the automata. The remaining excursions are
$$
L_a R_a^{-1},\quad R_a L_a^{-1},\quad
L_a L_a^{-1},\quad R_a R_a^{-1}.
$$
These simulate $a$, its inverse or a stay, respectively. If any simulation ever needs a missing half-edge, it goes to $G$ and realizes the whole remainder. Otherwise each simulation follows the same signed word until exit. An unfinished excursion or a junction test works too. Exiting by $B$ lands in $T$ or $G$, by $D$ in $S$, so every remaining move of the trace can be copied. Exiting by a test $C_j$ works in at least one automaton, since at least one ends nonaccepting. These cases exhaust the traces since no outside button points into a special state or its junctions.

Conversely a common accepted word gives a trace exclusive to $U_j$ among the $B$ predecessors of $T$. Use the corresponding excursions without stays, then $C_j$. Every simulation stays legal and ends accepting. At an ordinary junction the prescribed inverse has just one possible source. The other special state fails the test too. This proves PSPACE-hardness of checking one cover, namely the set of all $V_i$ for the return at $T$.

## Forcing the same decision at a common width

Let $N$ count the reference states so far. Add $h=2N$ extra states. Give each its own access button from $S$, a private button to $G$, and $B$ to $T$. Extend $P$ by fixed points and the loops at $G$ to all new buttons. This padding makes the width
$$b=k+h+1$$
ample on every command outside the one return being tested. The coverage argument is unchanged. The extra states cannot play the exclusive traces, including when the common accepted word is empty.

With a common accepted word, all $k+h+2$ predecessor types are mandatory at every $T$ seat, the extras and $V_i$ by private buttons and the two specials by their exclusive traces. The width fails regardless of seat budget. With one seat per state, width $b+1$ works.

With empty intersection, give every state two copies indexed 0 and 1 **except** each special state $U_j$ and its junctions, which get only index $j$. Lift all edges keeping the index, except that $P$ exchanges the two specials. This is defined since no other edge enters the single-copy region from outside. Both copies of $S,T,G$ are reached directly from the respective specials, and the access buttons and simulated moves reach every remaining copy.

At each copy of $T$ the $B$ arrivals are the $k+h$ ordinary and extra initial sources and one special. They cover by the claim and use exactly $b$ incoming branches. Likewise the $D$ arrivals at each copy of $S$ omit one special, covered by the same argument. At $G$ every inverse is already supplied by its own loop. Everywhere else every prescribed predecessor type occurs. Outside $B$ at $T$, any single command has at most $2N$ arrivals per seat since each extra state uses its own private button, $P$ is bijective and no other buttons leave extras. Number arrivals independently to obtain the partial injections. This proves exact trace equality by the compiler and uses fewer than twice the reference seats.

In the empty case, $b-1$ is impossible because the $k+h$ private predecessors already fill every seat at that width, leaving no room for the specials. Thus the two alternatives differ by exactly one branch. This is a worst-case decision result, separate from the polynomial checks for [fully observable inverse choices](../boards/branch_back.md#preserving-each-actual-return-option), the [forward capacity inequalities](../boards/branch_slots.md) and the [single tower undo](../puzzles/hand_switch.md#watching-one-undo). This reduction uses growing widths and a growing number of buttons. A [later reduction](../boards/trace_fixed.md#many-starts-behind-one-inverse-path) keeps two total buttons and one color at every fixed width $b\ge2$, with states distinguished by signed walks.

## Only two total buttons

There is also an NP-complete family with exactly **two** total commands, binary colors, pairwise forward-distinguishable states and a permutation button. The decision problem on this family takes the graph recipe below and a width. For general inputs [two total buttons already give PSPACE-completeness](../boards/trace_binary.md) using states that can be distinguished by signed walks. A [two-color reduction](../boards/trace_fixed.md#distinguishing-all-states-before-using-any-inverse) proves PSPACE-completeness even with pairwise forward distinction when the width is part of the input.

Let $\Gamma$ be a nonempty undirected circulant graph on $\mathbb Z_N$, $N\ge3$, specified explicitly. Adjacency depends only on differences. Replace each vertex by a pair of adjacent twins, joining all four possible pairs across each original edge. Label this new graph $H$ by $\mathbb Z_{2N}$ with twins $x,x+N$. Its independence number is still $\alpha(\Gamma)$, so its vertex cover number is
$$
\tau=2N-\alpha(\Gamma).
$$

Use one base layer of $2N$ red positions and one matching layer of the same length per positive undirected edge difference $d\le N$ of $H$. For $d=N$ match all twins. For $d<N$ match $0$ with $d$ and $N$ with $N+d$, retaining the other twin pairs. These are perfect matchings of allowed edges, and all cyclic translates together cover exactly $E(H)$.

Button $A$ advances the layer, keeping the position, and on wrapping to base also advances the position modulo $2N$. Thus all red positions of these layers lie on one cycle. Start at position zero of the base. Give each matched pair in each matching layer its own marker. Put all markers on a separate $A$ cycle with one green marker and all others red. Add a green state $T$ fixed by $A$. Button $B$ sends each base position to $T$ and each matching position to its pair's marker. It fixes $T$ and all markers.

All states are forward accessible. The marker positions, the layered positions and $T$ are distinguished from one another as groups by their color sequences under $A$. Two distinct markers are distinguished by the position of green. Different layers can be distinguished by rotating one to base and pressing $B$, then reading the $A$ sequence. For two different positions on the same layer, rotate the first to position zero of any desired matching layer. The second cannot be the partner of zero in every layer because at least two different differences occur. Thus some such test distinguishes the positions. All types are forward distinct.

**The exact width is $\tau+1$.** Every $T$ seat needs a $B$ predecessor of type $T$ by color. Its red predecessors must form a vertex cover of $H$. Indeed before the next $B$ a trace starting at base can only move along $A$ and its inverse. Any matching layer and any cyclic shift of positions can be reached this way. The next $B$ identifies a pair since its marker has a unique future color sequence. Thus the red predecessor set must hit each translated pair. Conversely a vertex cover supplies every such continuation by going to the same marker. A $B$ from base itself has a common target, and walks with no $B$ are independent of the base position.

For a matching kit take $\tau$ copies of every state except $T$, which gets $2N$. Lift $A$ on the layered positions as a single cycle over all copies in the original cyclic order repeated $\tau$ times. Keep indices on markers and at $T$. Keep the copy index on all $B$ transitions except from base. Assign to the $2N$ copies of $T$ all translates of one minimum cover, one per copy. Each base position occurs $\tau$ times, so its copies supply those requests exactly. Each marker seat receives three $B$ arrivals, within budget. Every seat is reachable, and the cover test proves equality of traces. Button $A$ needs only one branch. On $v$ reference states the construction has at most $v^2$ seats.

Consequently the decision on these recipes is in NP by a vertex cover certificate, and NP-hard by clique hardness for circulants applied to the complement. See [Codenotti, Gerace and Vigna](https://doi.org/10.1016/S0024-3795(98)10126-X) and [Godsil and Rooney](https://arxiv.org/pdf/1502.00965#page=2). The restriction to nonempty graphs only removes a trivial case.

Here is a self-contained size check for that hardness step. For a simple graph on $l\ge2$ vertices number the vertices $1,\ldots,l$. Choose $D>3l^3$ and encode vertex $i$ by $a_i=i+Di^2+D^2i^3$. Take $D=3l^3+1$ and modulus $4a_l+1$. Sums of three encodings determine their multisets even modulo this modulus. There is no wrap or digit carry and the first three power sums recover the three elementary symmetric functions by Newton's identities. The same holds for sums of two by padding.

In the circulant with differences $a_i-a_j$ for oriented edges, the original graph embeds on the encodings. In a clique translated to contain zero each other element has a unique ordered representation $a_i-a_j$. For two such elements to differ by another edge difference $a_u-a_v$, one has $a_i+a_{j'}+a_v=a_j+a_{i'}+a_u$. Equality of multisets forces $i=i'$ or $j=j'$ since $u\ne v$ and there are no loops. Pairwise agreement in one coordinate implies a common first or a common second coordinate throughout. The other indices together with the common index form an original clique of the same size, by uniqueness of differences. Thus clique number is preserved at polynomial size.

## Checks and limits

Run **python -B lab/test_trace_price.py**. The [independent replays](../../lab/test_trace_price.py) compare signed coverage with explicit product reachability for 196 small pairs of inverse automata. Three two-generator examples check both seat graphs, full signed traces from the start and the used widths. One case needs an inverse move to reach acceptance. For the two-button family a separate check enumerates every predecessor set of every nonempty circulant recipe on three through six vertices. It compares the marker images under all shifts to the cover condition and computes the independence number separately. These results are mathematical and computational, without a physical trial or formal verification. No historical priority is claimed.

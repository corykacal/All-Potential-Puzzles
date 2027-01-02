# How much does watching the way back cost?

Two buttons and a win bit suffice to separate three optimization problems by an arbitrarily large factor. With $n\ge2$ red states and one green state, the same rules can cost **one, two or $n$ branches per button** depending on what the player can observe. We give an exact compiler for the middle problem and a criterion for a single command with grouped return choices.

## A two-button challenge

Start at red $n-1$. Button $A$ decreases the red index by one, stopping at zero, and fixes green $G$. Button $B$ takes every red to green and green to red zero. The goal is green. All states are reachable by forward commands.

A physical seat has one display color. As in the [directed compiler](branch_slots.md#the-contract), a command has at most $b$ branches, each a partial injection on seats. A defined forward command has exactly one working branch at that seat. Its inverse can be used from the other end. Each completed move costs one. A route can be reset by reversing its actual branches. The observer sees the colors and signed command names, with branch numbers hidden. Require every physical seat to be reachable using forward commands from the start.

| What must agree | Minimum width | Minimum seats at that width |
|---|---:|---:|
| Forward verdicts after every word | 1 | 2 |
| All finite signed traces | 2 | $3(n-1)$ |
| All forward and inverse choices up to bisimulation | $n$ | $n+1$ |

In the first row the display bit itself is a complete state. $A$ fixes the bit and $B$ toggles it.

A **signed trace** gives the initial color, then the direction, command and resulting color at each step. It records one possible walk. A player who can inspect alternatives from the *same* position sees more. For example after reversing $B$ from green, can the player choose a red seat with exactly three successive inverse $A$ moves possible before getting stuck? Matching this branching behavior is the last row.

Every red has a distinct trace language. At red $i>0$ the longest run of inverse $A$ has length $n-1-i$, whereas at red zero the run is unbounded. Yet every red trace can be played from red zero. Map all red states to zero and keep green. Each signed move still exists with the required color. In particular green can support the whole set of return traces using only zero as its red predecessor. Bisimulation, defined below, must preserve all $n$ distinct options.

**Exact trace cost at any width $b\ge2$.** The minimum is
$$
n-1+2\left\lceil\frac{n-1}{b-1}\right\rceil .
$$
Each reachable physical seat has the trace language of the reference state reached by any forward path to that seat, since a forward word has a unique endpoint. Write $m_i,m_G$ for the positive counts of those types. Every zero seat needs an incoming $B$ from green. Every green seat needs an incoming $B$ from zero, because it must support reversing $B$ followed by arbitrarily long runs of inverse $A$. No positive red type supports the latter. Thus $m_G=m_0$. Incoming capacity at green gives
$$m_0+n-1\le\sum_{i=0}^{n-1}m_i\le b m_G.$$
This rules out width one and proves the formula's lower bound.

Take one copy of each positive red, and $t=\lceil(n-1)/(b-1)\rceil$ copies each of zero and green. Arrange these last $2t$ seats in one alternating forward $B$ cycle. Distribute the positive reds' $B$ edges among green seats, at most $b-1$ per seat. Use $A$ as a loop on each zero and green seat. It follows the original chain on positive reds with the final step going to any zero copy. All seats are reachable. Every inverse offered in the kit projects to a legal one, and every original trace can be lifted. Where an inverse $B$ requires a missing red predecessor, use the zero predecessor instead and play the remainder there by the red-to-zero map. Equivalently apply the trace criterion below.

The positive red states deliberately have identical forward futures. The gap measures the extra cost of inverse observations, even with every forward command available. It does not require any additional memory in the forward referee.

## Preserving each actual return option

For a finite colored reference with partial forward functions $f_a$, match states by color and by their sets of possible next classes for each **signed** command. Start with the color partition and repeatedly split classes by these sets until stable. This is strong bisimulation on the signed transitions. A bisimulation matches moves both ways, with matched endpoints themselves related. It implies equality of traces by induction. Conversely the challenge above shows how trace preservation by a device may lose choices from a given position.

Use a single seat per stable class. The quotient still has partial forward functions. The inverse transitions are exactly the reversed quotient edges, because every member of a stable class sees the same predecessor classes. The least width for each command is its largest quotient indegree, with a lower bound of one if positive widths are stipulated. For necessity apply the same refinement to the disjoint union of reference and kit. From matched starts, every reachable reference class needs a representative and every inverse option to a distinct class needs its own branch at that seat. For sufficiency number the incoming edges independently at each destination. A branch is injective since no two arrivals there share a number. Thus hidden copies cannot improve this cost. If every named state must be retained, give each a distinct color.

There is also a direct extension to a directed multigraph where several forward choices per command are allowed. Require every named edge option at both ends over every seat, counting parallel options separately. Minimum width for one command is the largest of its in- and outdegrees. The two degree bounds hold locally. For sufficiency take one seat per vertex and separate its source and target copies to form a bipartite multigraph. Color the edges by matchings. Indeed adding dummy edges to pair deficits makes it regular at the maximum degree, and a nonempty regular bipartite multigraph has a perfect matching by Hall's theorem. Remove such matchings successively and discard dummy edges. This is the classical bipartite edge-coloring argument.

## Exact signed trace compiler

Return to partial deterministic forward commands and arbitrary signed walks. Assume first that every reference state is reachable by forward words. We require the same of the kit. Only the signed traces from the start must agree. The following construction solves simultaneous feasibility for positive widths $b_a$ and gives a finite test at any seat budget.

Let $L_v$ be all finite signed traces from $v$. Merge states with equal $L_v$. This preserves the languages. Indeed the initial color is fixed, and taking a forward command when possible gives a unique residual language, so every merged forward edge is well defined. For inverse $a$, the union of predecessor languages is identical for members of a class, since it consists of the continuations after that inverse move. Merging adds no traces by induction on length. Use $v,w$ for the resulting **types**, and $s$ for the start type.

For each command $a$ and destination type $w$ put
$$
P_{aw}=\{v:f_a(v)=w\}.
$$
A set $C\subseteq P_{aw}$ covers this return if
$$
\bigcup_{v\in C}L_v=\bigcup_{v\in P_{aw}}L_v.
$$
Keep the inclusion-minimal covers of size at most $b_a$, including the empty cover when $P_{aw}$ is empty. These are finite tests even though traces have unbounded length. For two candidate unions, group their start states by color. From each paired subset follow every signed command and group the successors by observed color. A nonempty group opposite an empty one witnesses inequality. Otherwise continue until no new subset pair occurs.

Coverage can be genuinely collective. Take three red sources, each with $A$ to a common sink. Only the first and third have $B$ to a second sink, and only the second and third have $C$ to that second sink. There are no other edges. The third source's language is the union of the first two, since each first move has the same destination whenever available. For the inverse of $A$ the minimal covers are the third source alone and the first two together. This local example uses several starting states.

**Integer test.** Choose positive counts $m_v$ and nonnegative integers $z_{awC}$ over the retained covers, satisfying
$$
\begin{aligned}
\sum_{v\in P_{aw}}m_v&\le b_a m_w,\\
\sum_C z_{awC}&=m_w,\\
\sum_{C\ni v}z_{awC}&\le m_v \qquad(v\in P_{aw}).
\end{aligned}
$$
If $s$ has no incoming edge under any command, add $m_s=1$. Minimize $\sum_v m_v$ for the least seat count. With no start equality, unbounded feasibility is also rational linear feasibility with $m_v\ge1$, by clearing denominators. The extra equality can prevent scaling, so in general use integer feasibility.

**Necessity.** Forward reachability and determinism give every physical seat a unique type by taking the residual signed language after a forward prefix. Each type occurs. Every physical forward edge therefore has the prescribed target type. At each seat of type $w$, its incoming $a$ sources must include a cover, since all and only the required inverse continuations occur. Count one chosen minimal cover per seat. Each source seat can be used only once by $a$, giving the last inequality, and counting all arrivals gives the first. If nothing enters $s$, only the start seat itself can have that type.

**Sufficiency.** At each target seat reserve one distinct incoming source seat of every type in its chosen cover. The last two conditions allow this separately for every command and destination. A source type has only one destination under that command. Fill unused capacity with all remaining required arrivals arbitrarily, then number them by branches. Induction on length now gives exactly $L_w$ at every seat of type $w$. For a forward move this uses the prescribed target type. For an inverse move it uses precisely the covering equality.

**Making every seat reachable.** Choose a start seat. Every type has some forward-reachable seat, by lifting its reference path. Every inaccessible seat has an incoming edge, by the cover condition and the start equality. Its predecessor is itself inaccessible. Thus if any inaccessible seat exists, there is a directed cycle of them. Choose an edge $v\to y$ on that cycle and a reachable seat $u$ of the same type as $v$. Let $u\to z$ be its edge for the same command. Swap the two destinations. Each target still has exactly the same multiset of source types. All old reachable paths can be recovered by replacing $u\to z$ with the detour $u\to y$ around the old cycle to $v$, then $v\to z$. This reaches new seats. Repeat until none remain and renumber branches. Thus the local cover constraints are sufficient even under the global reachability requirement.

If all reference types must be represented with their entire trace languages but extra copies need not be forward reachable, simply omit the start equality and cycle repair. If only the start matters and arbitrary forward-inaccessible states with new trace types are allowed, the necessity argument for that larger model would need additional work.

## When only groups of returns are promised

An intermediate contract keeps named forward states and groups their reverse options into disjoint blocks. For example one might require each predecessor **color** from every seat, with no promise about longer inverse tests. Let $P_{aw}$ now refer to the named predecessors and let $\mathcal B_{aw}$ partition them. Require only that each block has an incoming representative at each $w$ seat. The exact conditions on positive integer counts are
$$
\sum_{v\in P_{aw}}m_v\le b_a m_w,\qquad
\sum_{v\in B}m_v\ge m_w\qquad(B\in\mathcal B_{aw}).
$$
Reserve one arrival per block at every seat, then distribute the surplus. For this variant keep every state but impose no single-start reachability requirement.

With **two or more commands**, even one block per nonempty fiber gives worst width $n$ on $n$ states. Use a cyclic permutation and a reset to a constant. The reverse requirements around the cycle force all multiplicities equal. The reset then costs at least $n$, attained on one copy per state.

With **one command** there is a sharper classification. Put $d=\max(1,\max_w|\mathcal B_w|)$. The minimum width is $d+1$ exactly when there is a directed cycle satisfying both conditions below. Otherwise it is $d$.

1. Every cycle vertex has exactly $d$ blocks.
2. At some cycle vertex the cycle predecessor shares a block with another predecessor.

To prove necessity of the extra branch, note that at width $d$ each of the $d$ blocks at a saturated vertex $w$ has total exactly $m_w$. Thus its cycle predecessor has count at most $m_w$, strictly less when sharing. This cannot hold around the indicated cycle.

For sufficiency use width $b=d$ if there is no obstruction, or $b=d+1$ otherwise. A component of a partial function ends in a terminal vertex or a cycle. Work in positive rationals and scale at the end. Give a terminal vertex any positive count. A fully saturated cycle has no shared cycle block, so give its vertices equal counts. On any other cycle pick one vertex with a spare branch. At each other vertex $w$ choose the ratio of cycle predecessor count to $m_w$ to be one if its block is a singleton and $1-\epsilon$ otherwise. Choose the remaining ratio at the spare vertex to make the product one. For small positive rational $\epsilon$ this last ratio is at least one and strictly below two, so all cycle counts can be assigned consistently.

Split remaining mass in each shared cycle block positively among the off-cycle members. At the spare vertex allow the cycle block total to be between $m_w$ and $2m_w$, strictly above the predecessor count if shared. For every other block, including all blocks in the incoming trees, distribute exactly the target count among its members in positive shares and continue toward the leaves. Disjoint predecessor fibers make these assignments consistent.

Consequently with at most $h\ge1$ blocks per target the sharp unary worst width is $\min(n,h+1)$. The all-to-one reset attains it by using $h$ blocks with a shared self-loop block if $h<n$, and singleton blocks otherwise.

## When forward minimality closes the gap

Call a trace private if only one reference state can start it. Suppose the reference is forward minimal, meaning different states have different forward verdicts or command availability on some word. **If the forward graph is strongly connected, every state has a private signed trace.** Consequently the least positive signed trace width for each command is its maximum incoming degree or one, whichever is larger. Extra seats cannot save branches.

Choose a trace with the smallest nonempty set $U$ of possible starts. If $a$ is defined anywhere on $U$, prepend an inverse $a$ with a specified new initial color. The possible starts are exactly $f_a(U)$ restricted to that color. For each nonempty result minimality forces the same size as $U$. Thus $a$ is defined everywhere on $U$, maps it injectively to another minimum set and produces a single color. Induction gives identical forward futures for all of $U$, so $|U|=1$. Prepending the reverse of any forward path from that state now gives a private trace for its endpoint. Every predecessor is mandatory in a cover since it can produce its private trace.

**Reachability alone does not suffice.** Take $2d$ red states numbered cyclically starting at zero, $d\ge2$, plus two absorbing states $G,R$ and a further state $T$. Only $G$ is green. Command $A$ advances around the cycle, $B$ sends the first half to $G$ and the second half to $R$, and $C$ sends the cycle to $T$. At $T$ only $A$ changes the state, sending it to $G$. All states are forward reachable and forward distinguishable. In particular the tests $A^j B$ see all rotations of a block of $d$ green responses followed by $d$ red ones.

Bisimulation costs $2d+1$ branches by the arrivals at $T$. Signed traces cost exactly $d+1$, with $2d+4$ seats at this width. All cycle counts equal some $m$ since the sole inverse $A$ option at each cycle vertex must occur. Each green seat needs an inverse $B$ option to zero, distinguished among its red predecessors by $A^{d-1}B$ ending green. Thus $m_G\le m$ while $dm+m_G\le b m_G$, giving $b\ge d+1$. At equality the $C$ capacity at $T$ forces $m_T\ge2m$.

For attainment take one of each state except two copies of $T$. Let $C$ send one opposite pair of cycle vertices to each copy, then split the remaining vertices equally. At $T$ keep $B,C$ as loops. Each copy can supply every inverse $C$ continuation from the cycle because an opposite pair covers all cycle languages. Before leaving the cycle a walk uses only signed $A$ moves and the two representatives stay opposite. On leaving, $C$ has a common target type and $B$ has both possible targets represented. All other inverse covers hold directly. The $A$ indegree at $G$ is three, within the budget.

## What the proof assistant checks

[SignedReturn.lean](../../proofs/SignedReturn.lean) verifies all three rows for this two-button family. The theorems `forward_only`, `sharp` and `branching` give necessary and sufficient width and seat bounds. In particular the signed result includes arbitrary widths, the inverse test at every green seat, the construction with injective branch labels, forward accessibility and exact trace agreement. `Partial.lower_bound` covers hidden machines with initially partial forward commands. Matching the total reference forces both commands to work at each forward-accessible seat.

The general integer criterion, grouped returns, the private trace argument and the geometry are outside this Lean file.

## Context and checks

[Kıyak and Say, equation (3) and Theorems 4–5](https://arxiv.org/pdf/2204.06025#page=11) study forward automata and incoming capacities. The [forward-only bound](branch_dfa.md) allows copies with different inverse behavior. The distinction between traces and bisimulation is classical, as surveyed by [van Glabbeek](https://cgi.cse.unsw.edu.au/~rvg/pub/spec1.pdf). Requiring a lift of every option is related to [locally surjective graph homomorphisms](https://www.sciencedirect.com/science/article/abs/pii/S1574013708000178). The results here combine signed trace coverage with bounded incoming multiplicities, forward accessibility and exact branch and seat costs. Historical priority has not been established.

Run **python -B lab/test_branch_back.py**. The [bounded compiler and tests](../../lab/test_branch_back.py) check the two-button family through six red states, the collective cover, merging and cycle repair. For two states and two commands the tests also compare against direct enumeration of seat wirings through three seats on reachable references with distinct trace types. All 1,728 partial unary tables with three states colored from three colors are checked against multiplicities one through three. A failed bounded search alone does not imply impossibility at every size.

The returned partial injections can use the [shared plate](../universal/lane_plate.md). The observation model hides the branch names even if a physical controller shows them. We make no claim that the player can find an enabled return on the first attempt, that observed traces suffice to choose a strategy, or that a manufactured kit has been tested.

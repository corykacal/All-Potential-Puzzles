# What one-way moves cost

## Summary

A machine of solid parts alone can run every motion backwards. So its moves form a symmetric
relation. A puzzle can have one-way moves. This note asks what is lost when a one-way puzzle is
built from solids alone, and how much hidden memory the solids need to lose nothing else.

The answers, with their status.

1. **Only traps are lost.** A trap is a position, reached from the start, from which the goal can
   no longer be reached. A symmetric machine that can reach its goal has no trap (Lean-accepted).
   Everything measured from the start survives: the reachable positions, solvability, the length of
   a shortest solution, and every play of at most T moves. The history machine keeps all of it, and
   every play of it is a legal play with some moves taken back (Lean-accepted).
2. **Strict take-back costs the whole history.** Call a machine faithful if every play of it,
   after each taken-back move is cancelled against the same move made just before it, leaves only
   moves made. A faithful machine that plays every play of at most T moves has at least as many
   configurations as there are such plays (Lean-accepted injectivity; the count is a one-line
   consequence). The history machine meets this bound exactly (Lean-accepted). When every position
   has at least b moves, that is at least about T log2 b bits, not a power of log T.
3. **Exact reachability and exact shortest lengths cost only a counter, if the counter is pruned.**
   The plain layered copy (position, time) with undirected moves is wrong (Lean-accepted
   counterexample). Keeping only the copies (q, t) with q reached in exactly t moves is right
   (Lean-accepted). A counter with values 0 to min(T, D) + 1 is enough, where D is the largest
   distance from the start (Lean-accepted). In the worst case a position needs about min(T, N)/3
   hidden copies, where N is the number of positions (Lean-accepted key lemma; written proof of the
   count; computed check that the pruned machine meets it exactly on that family).
4. **One-way moves are worth directed search.** The pruned counter needs to know which positions
   are reached in exactly t moves. For puzzles given by short rules this is hard. Written proof,
   relying on Reingold's theorem: a uniform solids-only simulation with h(n) hidden bits, for
   puzzles whose positions are n-bit strings, puts nondeterministic linear space inside
   deterministic space O(n + h(n)). So h(n) = O(n) would settle the first LBA question (whether
   NSPACE(n) = DSPACE(n)), and h(n) = O(n^(2-e)) for some e > 0 would improve Savitch's theorem.
   Written sketch, relying on Savitch and on Lange, McKenzie and Tapp: h(n) = O(n log T), so
   O(n^2) for all plays, is enough. So the hidden memory needed is about n^2 bits unless Savitch's
   theorem can be improved.
5. **One latch for all one-way moves, and what it needs physically.** A wheel with three stops that
   turns only forward turns the symmetric machine on (position, stop) into the puzzle itself, move
   for move, for all one-way moves at once (Lean-accepted). Two stops cannot do it
   (Lean-accepted). A part that only falls and is never lifted gives only finitely many one-way
   events (Lean-accepted). The weakest physical assumption we can state is quasi-static motion of
   an untouchable pawl that leaves a rest position only downhill (written, informal).

## 1. Terms

A **one-way puzzle** has a finite set Q of positions, a move relation E on Q, a start s and a set
of goal positions. A move from p to q need not come with a move from q to p. A **play** is a walk of
moves from the start. Its **length** is its number of moves.

A **solids-only machine** has a set C of configurations, a symmetric move relation H on C (if H
joins c to c' it also joins c' to c), a start configuration c0, and a map that gives the **shown
position** of each configuration. A move of H that changes the shown position is a **shown move**.
The other moves are **hidden moves**. The configuration minus the shown position is the **hidden
memory**. When the configurations are pairs (position, m) with m in a set M, the hidden memory has
log2 |M| bits.

A **trap** of the puzzle is a position reached from the start from which no goal can be reached.

We compare a puzzle and a machine by these properties, for a bound T on the length of plays.

* (R) The shown positions reachable within T shown moves are exactly the positions the puzzle
  reaches within T moves.
* (D) For every position, the least number of shown moves to a configuration showing it equals the
  least number of moves of the puzzle to it (when this is at most T).
* (P) Every play of the puzzle with at most T moves can be played on the machine, shown move by
  shown move, each shown move along the puzzle move in its own direction.
* (F) Faithful: every play of the machine, after cancelling each taken-back move against the same
  move made just before it, leaves only moves made.

## 2. What is known and used

* Bennett's history tape ([Logical reversibility of computation, 1973](https://www.cs.princeton.edu/courses/archive/fall04/cos576/papers/bennett73.html)):
  a reversible machine keeps a record of its steps so that each step can be undone. The history
  machine below is this idea applied to a puzzle.
* Bennett's pebble game and the later analysis of time and space for reversible simulation
  ([Li and Vitanyi, Reversible simulation of irreversible computation by pebble games](https://arxiv.org/pdf/quant-ph/9703009);
  [Levine and Sherman, An analysis of Bennett's pebble game](https://arxiv.org/pdf/math/9508218)).
* Lange, McKenzie and Tapp, [Reversible space equals deterministic space](https://centre.santafe.edu/thermocomp/Reversible_space_equals_deterministic_space)
  (J. Comput. Syst. Sci. 2000): every deterministic machine of space S has a reversible machine of
  space O(S), at the price of exponential time.
* Lewis and Papadimitriou, symmetric Turing machines (1982): machines whose configuration graph is
  undirected. See [Symmetric Turing machine](https://en.wikipedia.org/wiki/Symmetric_Turing_machine).
  A solids-only machine is exactly such a machine, with the player in the role of the guesses.
* Reingold, [Undirected connectivity in log-space](https://www.cs.cornell.edu/courses/cs682/2008sp/Handouts/Reingold05.pdf)
  (2005, journal 2008): SL = L. By the usual scaling, undirected reachability on a graph with 2^m
  vertices whose edges can be tested in space O(m) is decidable in deterministic space O(m).
* Savitch (1970): NSPACE(s) is contained in DSPACE(s^2). Whether s^2 can be lowered is open.
  Whether NSPACE(n) = DSPACE(n) is the first LBA question (Kuroda 1964), also open.
* Immerman and Szelepcsenyi (1988): inductive counting, NSPACE(s) is closed under complement.
* Motion planning with gadgets separates reversible and one-way gadgets:
  [Demaine, Hendrickson, Lynch and others, gadget framework](https://erikdemaine.org/papers/Gadgets_ITCS2020/paper.pdf),
  [Traversability, reconfiguration, and reachability in the gadget framework](https://ar5iv.labs.arxiv.org/html/2204.00600)
  (one-state gadgets with only undirected tunnels are easy, directed tunnels make it NL-complete or
  NP-complete), and [PSPACE-completeness of reversible deterministic systems](https://arxiv.org/pdf/2207.07229).
* Feynman's ratchet and pawl (Feynman Lectures on Physics, Volume 1, Chapter 46): a pawl at the same
  temperature as the wheel slips back, so a ratchet is one-way only when the energy of a fall is
  large compared with thermal energy.

**Searched, no earlier result found** for the combination studied here: puzzles built from solids
with hidden memory, the exact cost of faithful take-back, and the link between the hidden memory of
a solids-only puzzle and Savitch's theorem. Searches: reversible simulation of irreversible
computation and Bennett pebbling; reversible space equals deterministic space; symmetric Turing
machines and symmetric space; Reingold undirected connectivity and Savitch; reversible
deterministic gadgets and one-way gadgets in motion planning. The individual ingredients are all
classical. The link to symmetric machines is close to immediate once stated, so a source may exist
that the search did not find.

## 3. Only traps are lost

**Theorem A (no traps; Lean-accepted, `no_trap`).** In a system whose moves can all be run
backwards, if the start reaches the goal in m moves and the start reaches x in n moves, then x
reaches the goal in n + m moves: go back to the start, then on to the goal.

**Theorem A' (trap lost; Lean-accepted, `trap_lost`).** Take a symmetric machine and a puzzle.
Suppose the machine shows every position that the puzzle reaches, the machine can reach a goal, and
from any configuration the machine reaches a goal only if the shown position can reach a goal in
the puzzle. Then the puzzle has no trap.

So a puzzle with a trap cannot be copied by solids in the sense of "from here you can still win".
What replaces a trap is a detour: from a trap position the machine can still win, but only by taking
back moves. Theorem B shows that nothing measured from the start is lost.

## 4. The history machine

**Definition.** A configuration is a legal play of at most T moves, stored newest position first.
The shown position is the last position of the play (the start for the empty play). A move of the
machine records one more legal move, if fewer than T are recorded, or removes the newest one. This
relation is symmetric by definition.

**Theorem B (Lean-accepted).**

* `history_record`: every configuration the machine reaches is a legal play of at most T moves.
* `history_moves`: every move of the machine adds one legal move or removes the newest one. So every
  play of the machine is a legal play of the puzzle with some moves taken back.
* `history_reach` and `history_lift`: a position shown after n machine moves is reached by the
  puzzle in some k moves with k at most n and at most T. A position the puzzle reaches in k moves,
  k at most T, is shown after exactly k machine moves.
* `history_same`: for every n at most T, the machine reaches a goal within n moves exactly when the
  puzzle does. So (R), (D) and (P) hold, and solvability within T moves is the same.
* `history_faithful`: the machine is faithful (F).

**Size.** A record of T moves needs T slots. With b the largest number of moves from a position,
each slot needs ceil(log2 b) bits for the index of the move, or n bits for the position when
positions are n-bit strings, plus a counter of ceil(log2 (T + 1)) bits.

**Towards solid parts (written sketch, not checked in Lean).** The history machine is a puzzle whose
moves can be undone and whose move test is a small circuit. Take a picture of T flag bits and T
data slots of n bits. A move is legal when exactly one slot changes: the first empty slot is filled
with a successor of the last filled slot, or the last filled slot is emptied. A circuit with
O(T (n + g)) gates tests this, where g is the number of gates of a circuit that tests a move of the
puzzle. The theorem `one_small_box` of CircuitBox.lean turns such a test into pieces and rules of
at most three pieces with exact numbers of moves, and `rules_box` of PlatesOnRods.lean turns those
into a closed box of sliding unit-cube parts. The result has a number of parts polynomial in T, n
and g. The composition of these two repository theorems with this particular circuit has not been
written out in Lean.

## 5. Counters: the plain copy fails, the pruned copy works

**The plain layered copy.** Configurations are pairs (q, t) with t from 0 to T. A move p to q joins
(p, t) and (q, t + 1) in both directions. Undoing from (q, t + 1) may go to (p', t) for any p' with a
move p' to q, not only the p that was used.

**Theorem C (Lean-accepted, `layered_wrong`, by `decide` on a four-position puzzle).** Let the moves
be s to a, b to a, b to c. The plain layered copy reaches c along (s, 0), (a, 1), (b, 0), (c, 1). The
puzzle never reaches b or c. So the plain copy breaks (R).

Computed: among 300 random puzzles with 3 to 6 positions, the plain copy reached a wrong position in
90 and gave too short lengths in 7 more (lab program).

**Theorem D (pruned layers; Lean-accepted, `pruned_sound`, `pruned_complete`, `pruned_same`).**
Keep the copy (q, t) only when q is reached in exactly t moves, and join (p, t) to (q, t + 1) only
when p is such a copy. Then every reached copy (q, t) has q reached in exactly t moves, with t at
most the number of machine moves; every play of at most T moves is played move for move; and for
every n at most T the machine reaches a goal within n moves exactly when the puzzle does. The hidden
memory is one counter with T + 1 values.

**Theorem D' (saturated layers; Lean-accepted, `sat_same`, `sat_complete`).** Let L be at least the
largest distance from the start. Keep layers 0 to L - 1 as in Theorem D and one top layer L that
holds every reachable position, with moves inside it along the moves of the puzzle from reachable
positions. Then for every n the machine reaches a goal within n moves exactly when the puzzle does,
and every play of any length is played move for move. The hidden memory is one counter with L + 1
values.

**Why pruning works.** Each shown move changes the layer by at most one, so a copy in layer t needs
at least t shown moves. A reverse move lands only on a copy that is itself certified. So no false
position appears and no shortcut is shorter than the layer.

**What pruning does not give.** The pruned machine is not faithful (Lean-accepted,
`pruned_not_faithful`): with moves s to a, s to b, a to c, b to c, the play s, a, c followed by the
take-back of the move b to c lands on (b, 1). The past was replaced by a different legal past of the
same length. Computed: 50 of 300 random puzzles showed such a play within 20 random walks.

## 6. How small can the hidden memory be?

The answer depends on what is kept.

**(F) with (P): the whole history.** Theorem (Lean-accepted, `faithful_needs_history`): in a
faithful machine, two plays that the machine plays forward from the start and that end in the same
configuration are the same play. Proof idea: play the first forward and the second backward. The
cancelling only removes a taken-back move against the same move just before it, so only moves
made remain exactly when the second play is the newest part of the first. By symmetry the first is
the newest part of the second, so they are equal. Consequence (written, one line): with (P), the
machine has at least as many configurations as the puzzle has plays of at most T moves. The
history machine has exactly that many configurations and is faithful, so it is optimal. If every
position has at least b moves, there are at least b^T plays, so at least T log2 b bits. The Lean
model has no hidden moves. With hidden moves the same argument works after deleting their letters
(written, not checked).

**(R), (D) and (P): about log2 min(T, N) bits.** Upper bound: the pruned or saturated counter
(Lean-accepted). Lower bound (written proof, with the key step Lean-accepted as `apart` and
`spread_family`). Take the path a_0 = s, a_1, ..., a_3k and one more position p with moves from
a_3j to p for j = 1 to k. So N = 3k + 2 and p is at distance 4. Let T be at least 3k + 1. By (P) the
play a_0, ..., a_3j, p is played. Let c_j be the configuration right after its last shown move and
y_j the one right before it, showing a_3j. So c_j is reached with 3j + 1 shown moves and lies one
move from y_j. By (D) every configuration showing a_3j needs at least 3j shown moves. By `spread`,
a configuration reached with n shown moves is never one move away from a position at distance more
than n + 1. So c_i and c_j differ for i different from j (`spread_family`). Hence at least k
configurations show p. Computed: the pruned machine has exactly k copies of p on this family for k
from 1 to 8, so the bound is met. Adding unused positions or shortening the path gives the
statement for every T and N: some position needs at least about min(T, N)/3 hidden copies, and
min(T, N) + 2 always suffice.

**(R) and (D) without (P): no hidden memory.** Keep only the moves of a tree of shortest plays. This
symmetric machine on the positions themselves reaches exactly the reachable positions at exactly
their distances (written proof, immediate). It only lets the player play shortest plays.

**Uniform machines: about n^2 bits, unless Savitch's theorem can be improved.** The constructions
above need to know which positions are reached in exactly t moves. For a puzzle with 2^n positions
given by short rules that knowledge is not available. Now the size of the rules matters.

*Model.* A puzzle of size n has positions that are n-bit strings. Whether a pair is a move, whether
a position is the start, and whether it is a goal can be decided in space O(n) from the description
of the puzzle. A uniform solids-only simulation with h(n) hidden bits assigns to every such puzzle a
symmetric machine on (n + h(n))-bit configurations, with moves, start and goals decidable in space
O(n + h(n)) from the description. It must keep solvability: the machine can reach a goal exactly
when the puzzle can.

**Theorem E (written proof, relying on Reingold's theorem).** If such a simulation exists, then
NSPACE(n) is contained in DSPACE(O(n + h(n))).

*Proof.* Take a language decided by a nondeterministic machine M in linear space. For an input x of
length m, let the puzzle have the configurations of M on x as positions (O(m) bits), the steps of M
as moves, the start configuration as start, and the accepting configurations as goals. Then x is
accepted exactly when the puzzle is solvable. The simulation gives an undirected graph on
2^(O(m) + h(O(m))) configurations whose edges can be tested in space O(m + h(O(m))). Add one vertex
joined to all goal configurations. Reingold's algorithm, run on this graph with every edge query
recomputed when needed, decides reachability in space O(m + h(O(m))). The first step of his
algorithm makes the graph regular of constant degree. This only needs, for a vertex and a number i,
the i-th neighbor, which is found by running through all configurations in the same space. End of
proof.

*Consequences.* If h(n) = O(n), then NSPACE(n) = DSPACE(n), which would answer the first LBA
question. If h(n) = O(n^(2-e)) for some e > 0, then NSPACE(n) is contained in DSPACE(n^(2-e)), which
would improve Savitch's theorem. The same argument with explicit graphs: if a logspace map turns
every explicit one-way puzzle into an explicit solids-only machine that keeps solvability, then
NL = L.

**Theorem E' (written sketch, relying on Savitch and on Lange, McKenzie and Tapp).** There is a
uniform solids-only simulation with O(n log T) hidden bits, so O(n^2) bits for all plays
(T = 2^n), that keeps (R), (D) for shown moves, and (P).

*Construction.* A configuration is (v, t, r, d, w). Here v is the shown position, t a counter, r a
register for one position or empty, d a flag saying whether r holds a successor of v or a
predecessor, and w the tape of a reversible checker. The checker tests whether a position p is
reached in exactly t moves. Savitch's recursion does this deterministically in space
O((n + log T) log T), and Lange, McKenzie and Tapp make it reversible in the same order of space.
Its input is the lower pair: (v, t) if r holds a successor, (r, t - 1) if r holds a predecessor.
Hidden moves: write into the empty register any successor or any predecessor of v, or erase it;
run the checker one step forward or back. The only shown move is a swap. From (v, t, q, successor)
with the checker finished and saying yes, go to (q, t + 1, v, predecessor) with the same checker
tape. The lower pair is (v, t) on both sides, so the swap is its own reverse.

*Why it is right.* Every reached configuration has v reached in exactly t moves. A swap up keeps
this because v is, and q is a successor. A swap down needs the checker to say yes for (r, t - 1).
The configurations joined to a clean checker start form a single path that ends in one final
state, because a reversible machine has at most one step forward and one back from each
configuration. So hidden moves cannot reach a false "yes". Each shown move changes t by one, which
gives (D). Forward swaps are always possible from a reached configuration, because the checker says
yes for v at t, which gives (P).

*Price.* One shown move can take 2^(O(n log T)) hidden moves, because the reversible checker runs a
long search. The machine is not faithful (F): undoing may switch the past to another legal past of
the same length.

**Where inductive counting fits.** The pruned layers are the layers of inductive counting. A
nondeterministic machine can certify that q is reached in exactly t moves by guessing a play. A
symmetric machine cannot rely on a guess that it does not keep, because the player can walk back
through the guess and change it. It can keep the guess, which is the history machine (about T n
bits), or it can recompute, which is the checker (about n log T bits). Theorem E says that nothing
essentially better than Savitch's recomputation is possible unless Savitch's theorem is improved.
So one-way moves are worth exactly the gap between directed and undirected search.

## 7. The physical latch

The repository already has the logic and one geometry. OneLatch.lean shows that one latch, a
house rule with a button, serves all one-way moves of a box, and its strictest form is a wheel with
four stops that turns only one way. FallingLatch.lean shows that a pawl made of one domino, which
falls whenever there is room below it, makes this latch from sliding blocks. This section adds the
count of stops, the energy bound, and a statement of the physical assumption.

**Theorem F (Lean-accepted).**

* `ratchet3_iff`, `ratchet3_project`, `ratchet3_lift`: take the symmetric solid machine on pairs
  (position, stop), with stops 0, 1, 2 of a wheel, where a move p to q turns the wheel one stop
  forward and the same motion run backwards turns it one stop back. Add a pawl that lets the wheel
  turn only forward. The allowed moves are then exactly the moves of the puzzle, each with the wheel
  one stop forward. Walks of the machine and walks of the puzzle correspond one to one from every
  start stop. So the reachable positions, the shortest lengths and the traps are those of the
  puzzle. One wheel serves every one-way move at once.
* `ratchet2_fails`: with two stops, one stop forward and one stop back are the same, so the pawl
  lets the take-back of a move s to a pass.
* `falls_bounded`: if every solid move keeps a potential U and every fall lowers it by at least
  one unit, then the number of falls in any play is at most U at the start. A part that only falls
  and is never lifted gives only finitely many one-way events.

So a latch that can be used again and again must be lifted again by the hand, through a solid
contact, and then fall. Its states go round a cycle that is not its own reverse. A single part with
a cycle of states needs at least three states for this. Two binary parts, a latch and a button,
need four stops, because a cycle through the four states of two binary parts that changes one part
at a time has length four. That is the wheel of OneLatch.lean.

**The physical assumption, in terms of a potential (written, informal).** Let x be the places of
the parts that the hand moves, and z the place of the pawl. Let U(z) be its potential, its height
times its weight, or the energy of a spring.

* (Q1) Quasi-static rest. At every moment the pawl rests at a local minimum of U among the places
  allowed by the other parts. Nothing moves by its own speed.
* (Q2) Downhill only. The pawl leaves a rest place only when a solid part pushes it, or when room
  opens and it can move to a place of lower U. It never moves up by itself.
* (Q3) Out of reach. The hand touches only x, never z.
* (Q4) Calm. Each fall releases much more energy than shaking or heat can supply. For a gravity
  pawl this means the box stays upright and is never accelerated by more than gravity. For a spring
  pawl it means accelerations stay below the spring force divided by the mass of the pawl.

Under (Q1) to (Q3), the pawl's place depends on the history of x, not only on x: this is hysteresis.
A one-way step is a push up the gentle face of a tooth, which can be run back, followed by a fall,
which cannot. Each one-way move dissipates at least the energy of one fall, and the hand supplies it.
Without (Q2), with U constant, every motion can be run back (OneLatch.lean, `one_way_needed`;
FallingLatch.lean, `push_back`). Without (Q3) the hand lifts the pawl and undoes the move. Without
(Q4) the cheapest escapes work: turning the box over, shaking it, or tapping it lets a gravity pawl
jump back. Feynman's analysis gives the rate of such slips at a given temperature.

## 8. What is not shown

* The counting consequence "at least as many configurations as plays" is written, not in Lean
  (Lean proves the injectivity it rests on). The Lean model of faithful machines has no hidden
  moves.
* The lower bound of about min(T, N)/3 copies is written; only the separation lemma and the family
  statement are in Lean, with the needed properties of the family as hypotheses.
* Theorems E and E' are written proofs relying on Reingold, Savitch and Lange, McKenzie and Tapp.
  They are not checked in Lean. In E' the reversible checker is not spelled out; its time is
  exponential in n log T.
* Theorem E is conditional. It does not show that n^2 hidden bits are needed. It shows that fewer
  would prove a major open statement.
* The physical compile of the history machine goes through two repository theorems whose
  composition for this circuit is sketched, not checked. The checker machine is not compiled to
  parts at all.
* The potential assumptions (Q1) to (Q4) are stated, not derived from mechanics. Friction,
  elasticity of the parts and finite clearance are not treated. The coupling of every move of a
  puzzle to one wheel with three stops is logic only; the repository's box uses four stops.
* The nonuniform optimum for (R), (D) and (P) is settled only up to a factor of about 3 in the
  number of copies.

## 9. Files

* proofs/OneWayCost.lean: all Lean-accepted statements named above. Checked with Lean 4.12.0, core
  only. Axioms used: propext, Quot.sound and, for `spread_family`, Classical.choice.
* lab/one_way_cost.py: builds the history, plain, pruned and saturated layered machines and the
  wheel with three stops for 300 random puzzles with 3 to 6 positions and checks (R), (D), (P) and
  (F) by search. It also counts the copies of p in the family of Section 6. lab/test_one_way_cost.py
  runs the same checks as tests.

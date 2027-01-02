> The [index](../../index/theorems.md) gives the current status of each statement.

# B2. One prescription for a player who sees only the reading (finite mechanisms)

**Status: PROVED** (written proofs, no Lean) for the finite model below. The fixed point and the plain EXPTIME/PSPACE bounds are standard theory applied to this contract. The collapse, the effect of a one-step reset, and the hardness of exact hidden reset were not found in the sources searched; no priority is claimed. The polynomial-space argument in row e is that of [Larsen, Laursen and Srba (2014), Theorem 4](https://homes.cs.aau.dk/~srba/files/LLS:CONCUR:14.pdf), for reaching a state instead of playing forever.

## 1. Contract

* `Q` is a finite set of hidden states, `O` a finite set of readings, `r : Q -> O`. Write `F_o = r^{-1}(o)`, nonempty. Everything is listed explicitly; input size includes `|Q|`.
* Each of finitely many commands `c` gives every `q` a set `c(q)` of possible results. Empty means blocked. A *partial function* has `|c(q)| <= 1`. A *partial injection* is a partial function that is one-to-one on its whole domain in `Q`.
* The reference `R` lists at each reading `o` a nonempty set `M(o)` of visible moves the keeper may request. Move `m` has a nonempty set `S(o,m)` of allowed next readings. `R` is *deterministic* if all these sets are singletons; then write `o.m` for the target. Reset is the move, or the path of moves, that leads to a home reading `h`.
* On a request the player issues one command. It is *legal* on a set `B ⊆ F_o` if for every `q` in `B` it is unblocked and every result has a reading in `S(o,m)`. Rewards fit here too: also require every possible reward to equal the prescribed one. An illegal command loses.
* A prescription maps the visible history (readings, requests, own commands) to a command. It *wins from `B`* if, for every actual state in `B`, every endless request sequence and every outcome, it never issues an illegal command.

There are two contracts. **Home:** play starts in an unknown state of `F_h`. **Resume:** play may start at any reading `o`, in an unknown state of `F_o`. Resume is the literal reading of "from every state compatible with the current reading". The two have very different complexity.

For `c` legal on `B`, let `c(B)` be the union of the `c(q)`, and `c(B)_o = c(B) ∩ F_o`.

## 2. Exact characterisation and collapse

**Theorem 1.** Let `W` be the greatest family of nonempty sets, each inside one fiber, such that for each `B ∈ W` inside `F_o` and each `m ∈ M(o)` some command `c` is legal on `B` with every nonempty `c(B)_{o'}` in `W`. A prescription wins from `B` iff `B ∈ W`. `W` is closed under nonempty subsets. A winning prescription needs to remember only the current set `B`.

*Proof.* The defining operator is monotone on a finite lattice, so `W` exists. If `B ∈ W`, choose such a command at each member and request. By induction the actual state always lies in the current set, which is in `W`, so every command is legal. Conversely let `V` be the nonempty sets from which some prescription wins. Take `B ∈ V`, a request, and the command `c` the prescription issues. It is legal for every state of `B`. After a visible result `o'` the history is the same for every actual state in `c(B)_{o'}`, so the rest of the prescription wins from that set. Hence `V` is contained in its image under the operator, and `V ⊆ W`. A prescription for `B` also wins from any subset. ∎

**Nothing is learned when `R` is deterministic.** Every successful reading was prescribed, so `c(B)` lies in one fiber and the set is a function of the player's own commands. Nondeterministic commands do not change this. What remains is the keeper's free choice of requests.

**Theorem 2 (collapse to fibers).**

(a) *Resume, any commands, any `R`.* A winning prescription exists iff
> (★) for every `o` and every `m ∈ M(o)`, one command is legal on all of `F_o`.

A rule depending only on the current reading and request then suffices. With deterministic `R`, advance knowledge of the requests does not help.

(b) *Partial injections, deterministic `R` strongly connected.* Under (★) all fibers have equal size, and every command witnessing (★) maps `F_o` **bijectively** onto `F_{o.m}`. So every winning play from a whole fiber carries whole fibers onto whole fibers.

(c) *Home, partial injections, `R` deterministic and strongly connected.* A win requires `|F_o| >= |F_h|` for all `o`. If all fibers have equal size, a win from home is equivalent to (★).

*Proof.* (a) The first request at a full fiber forces (★), also with foresight when `R` is deterministic, by using requests of length one. Conversely, under (★) the family of all nonempty subsets of fibers satisfies Theorem 1. (b) A legal injective command gives `|F_o| <= |F_{o.m}|`. Around a directed cycle these are equalities, and an injection between equal finite sets is onto. (c) Injective commands preserve the size of the current set, which starts at `|F_h|`. With equal sizes every current set is a whole fiber, and every pair `(o,m)` is reached, so (★) holds. The converse is (a). ∎

Part (b) is the discrete twin of `hidden_control.md`: "`F_o` is carried onto `F_{o.m}` by one command" replaces "`F_y` is a translate of `F`". That note gets "onto" from compactness and the translation group. Here it comes from finiteness, injectivity and strong connection. For merging functions only "into" holds, and under the home contract the fibers alone do not decide. For example, let `0` be green and `1,2` blue, with `c: 0->1, 1->2` and `d: 2->1`, and always request blue. Home wins by remembering, but no command is legal on all of `{1,2}`.

**Silent moves.** Suppose one request may be met by a finite word of commands whose readings stay at `o` until the last. For partial injections and deterministic `R`, Theorem 2(a) is unchanged. A silent legal command maps `F_o` injectively to itself, hence permutes it, so the last command is already legal on `F_o`. For partial functions, see Theorem 3(f).

## 3. Complexity

"Complete" means under log-space or polynomial-time many-one reductions.

**Theorem 3.** Let `R` be deterministic, except in (e).

| | Setting | Complexity |
|---|---|---|
| a | Resume, any commands | P, by testing (★) |
| b | Home, partial functions, **even with a one-command reset requested at every reading and three readings** | EXPTIME-complete |
| c | Home, partial injections, `R` strongly connected with reset by a path of moves | EXPTIME-complete |
| d | Home, partial injections, each reading reachable in `R` has a request path of length `<= k` to home | time `|C|^k · poly`, so P for a one-command reset |
| e | One request per reading: `R` deterministic, or `R` nondeterministic with partial-function commands | PSPACE-complete (hard already for injections and deterministic `R`) |
| e' | One request per reading lying on a single cycle through home, partial functions or injections | NP-complete |
| e'' | One request per reading, nondeterministic commands and nondeterministic `R` | EXPTIME-complete |
| f | Resume with silent words, partial functions | PSPACE-complete |

**Upper bounds.** *b, c, e''.* There are at most `|O| 2^{|Q|}` sets, and Theorem 1 iterates in time polynomial in that number. If every fiber has at most `s` states the time is `2^s · poly`.

*d.* Every reachable set `B` has exactly `|F_h|` elements. Follow the reset path from it with the winning commands `c_1,...,c_k`. The image lies in `F_h` and has size `|F_h|`, so it equals `F_h`. Hence `B` is the preimage of `F_h` under `c_k...c_1`, by injectivity. There are at most `|C|^k` candidates per path. Fix one shortest path per reading and run the fixed point on the candidates.

*e, deterministic `R`.* The sets follow one path. Guess a legal path longer than the number of sets, using a counter. This is NPSPACE = PSPACE, and it also covers nondeterministic commands.

*e, nondeterministic `R`, partial functions.* When the reading splits a set, the parts have total size at most `|B|`, so each part is strictly smaller. Thus `B` wins iff there is an unsplit legal path longer than the number of sets, or an unsplit legal path to a split all of whose parts win. This recursion has depth at most `|Q|`, and each level is a nondeterministic polynomial-space search.

*e'.* Guess one lap. A legal lap sends `F_h` into `F_h`, so it can be repeated forever by monotonicity. Conversely a win contains a lap.

*f.* By monotonicity the pairs `(o,m)` are independent. For each, search for a silent word from `F_o` followed by a legal last command. This is reachability among subsets.

**Hardness for b.** Take an alternating machine using polynomial space `n` on a fixed input, with a clock so that every run halts. Accepting configurations loop forever and rejecting ones have no successor. Universal configurations have exactly two successors, `a` and `b`. Acceptance then equals "the existential side can continue forever", and this problem is EXPTIME-complete.

Use *tokens* `(head,q,p)` and `(cell,p,x)`. A configuration is the set of its `n+1` tokens. Readings are `h, w_a, w_b`. The fibers over `w_a` and `w_b` are copies of all tokens, and `F_h` is the initial configuration. For a transition `t` from state `q`, position `p`, symbol `x`, and for each source and target reading, one command does the following:
* it moves `(head,q,p)` to the new head token and is blocked at every other head token;
* it changes `(cell,p,x)` as `t` says and is blocked at the other symbols of cell `p`;
* it keeps the tokens of other cells.

It is legal on a configuration exactly when `t` applies, and it yields exactly the next configuration. At `w_a` and `w_b` the keeper requests `w_a`, `w_b` or `h`. A universal transition has commands only to its own branch's reading. An existential one has commands to both. The reset command sends every head token to the initial head token and every token of cell `p` to its initial token. It is always legal. Home requests `w_a`, which copies the tokens. The home player wins iff the machine accepts.

**Hardness for c.** Each transition command above is one-to-one, since exactly one head token and one token of cell `p` survive, and each command has one source reading. Replace the reset by a path. The first erasing command, chosen by the player, is defined on one head token only and sends it home, keeping all cells. At the `i`-th later reading the command does the same for one symbol of cell `i`. The last one enters `h`. On a configuration the player knows which to choose. All commands are partial injections and `R` is strongly connected.

**Hardness for e.** Use the construction of c with a deterministic clocked polynomial-space machine, one work reading whose only request is itself, and no reset. Home leads into this loop.

**Hardness for e'.** Reduce from 3SAT with tokens `(i,0),(i,1)` for the variables, and home `{(i,0)}`. Step `i` offers "keep" or "set `(i,0)` to `(i,1)`". A clause step offers one identity command per literal, blocked at the token that falsifies it. A cleaning step sends the token of variable `i` home, with one injective command per value. One lap succeeds iff the formula is satisfiable.

**Hardness for e''.** In the construction of b, drop the reset and the request labels. At a universal step use one command whose two outcomes are branch `a` with reading `w_a` and branch `b` with reading `w_b`. The player sees the reading, and the resulting set is exactly the chosen successor. Here observation supplies the alternation.

**Hardness for f.** Take a clocked deterministic polynomial-space machine. Let `F_o` be all tokens and `F_{o'}` one state. The commands are the silent merge of all tokens to the initial configuration, the silent transitions, a last command to `o'` blocked at all head tokens with a non-accepting state, and a return from `o'` to one head token. No transition is legal on the full fiber, so a silent word must first merge. Merging again only restarts the simulation. The last command is legal on a configuration iff it accepts. The return leaves a subset of `F_o`, which wins by monotonicity. ∎

## 4. Exact hidden reset is hard even when every command works from everywhere

Strengthen the home contract: **whenever the reading is `h`, each concealed starting state must be back at itself.** The current information is then a map `π : F_h -> Q`, and Theorem 1 holds with these maps in place of sets, requiring `π = id` at `h`.

**Theorem 4.** Let `R` be deterministic and strongly connected. Let all fibers have equal size, and let every command, on each fiber, be either wholly blocked or a bijection onto one fiber. So (★) is easy to test and the ordinary problem is in P. Deciding exact hidden reset is EXPTIME-complete. It stays so when every fiber is a copy of `{1..N} × Z_2` and each command, where defined, acts as `(i,b) -> (i,b+v_i)` for a vector `v ∈ Z_2^N`, so that all commands act through one commuting group. If each reading has a reset path of length `<= k`, the time is `|C|^k · poly`.

*Upper bounds.* There are at most `|Q|^{|F_h|} |O|` maps. With a reset path, `π` is the inverse of a product of at most `k` commands.

*Hardness.* Use the machine of Theorem 3b. The coordinates `1..N` are one bit per head token, per cell token, and per transition `t` (the register). The accumulated shift `s ∈ Z_2^N` encodes a configuration by setting its bits. Readings are `h, w, v_a, v_b` and checking paths that end at `h`.
* `h -> w` adds the initial configuration.
* At `w`, requests `a` and `b` lead to `v_a` and `v_b`. The player adds one register bit `t`. Universal transitions are offered only on their own branch.
* At `v_a` and `v_b` the forward request leads to `w`. The player adds register bit `t`, the old and new head bits and the old and new cell bits of some `t`.
* *Check at `w`:* the player adds one head bit of her choice, then for each cell in turn exactly one of its two bits, arriving at `h`. This can give zero iff the register is zero and `s` encodes a configuration.
* *Check at `v_a`, `v_b`:* the player adds, for some `t`, register bit `t` with its old head and old cell bits. Then for each cell in turn she adds one of its bits or nothing, arriving at `h`. Suppose `s` is a configuration plus register bit `t`. This can give zero iff `t` applies. The register forces the same `t`, the head must match, and at the scanned cell a wrong symbol would leave two set bits, which one addition cannot clear.

If the machine accepts, honest play passes every check and continues forever. Conversely suppose the player wins. By induction `s` is a configuration with empty register at each visit to `w`. She adds some `t`, and since the check could be requested, `t` applies. She then adds the vector of some `t'`. If `t' ≠ t` the register is nonzero at `w` and the check there fails. So `t' = t` and `s` is the successor. Thus she plays the alternating machine forever, and it accepts. Every command is a shift, bijective from one fiber to another. ∎

This contrasts with the reset criterion of `hidden_control.md`, where testing a generating set of loops settles resets. There the command over a path is unique modulo the stabilizer, so reset is a covering question. Here several different group elements may be offered for one visible move, and the choice among them carries the computation. With exactly one command per visible move the test is polynomial: propagate `π` from `h` and compare at each reading.

## 5. Puzzles

**Cups.** A bead is under one of `k >= 2` cups. Knob `i` jams, losing the game, exactly when the bead is under cup `i`. Otherwise it blinks a lamp and nothing moves. Blink the lamp forever. Every `k-1` possible positions share a safe knob, but all `k` do not. So no test on pairs, or on any bounded number of hidden states, can replace the whole fiber. This needs commands that can jam. If every command is always legal and the goal is to reach one known state, testing pairs is enough. With `k=2` there are two states, two commands and one reading. This is minimal: one state or one command cannot show the gap.

**Second Press.** Four pockets: `G1,G2` show green and `B1,B2` show blue. Knob **Y** moves `G1->B1`, `G2->B2`, `B1->G1` and jams at `B2`. Knob **X** moves `B2->G1` and jams elsewhere. The lamp must alternate green and blue forever and a jam loses. The bead starts in an unknown green pocket.
* Known start `G1`: press Y forever. Known start `G2`: press Y, X, then Y forever.
* Unknown start: Y is the only safe first press and it works from both. The second press must be Y if the bead is in `B1` and X if it is in `B2`, and the lamp is blue either way.

Both knobs are partial injections. **Four states are minimal for such a delayed failure** under deterministic `R`, for any number of commands.

*Proof.* Suppose at most three states, each home state wins when known, and every home request has a command legal on `F_h`. If `|F_h| = 1` the known and unknown games coincide. If there is one reading, home wins by Theorem 2(a). Otherwise `|F_h| = 2` and the other fiber is a single state `z`. A command legal on `F_h` leads to `{z}`, to one home state, or to all of `F_h`. Home states win. If the request leads to `z`'s reading, then a known home state must itself pass through `z`, so `z` wins. Hence the family of winning singletons together with `F_h` satisfies Theorem 1, and home wins. ∎

These are ideal rules with no built prototype. If a jam were harmless and felt by the player, "try X, then Y if it jams" would solve Second Press.

## 6. Machine checks

Run `python3 -B` in this directory (under a minute in total). `B2_solver.py` is the exact solver.
* `B2_check_small.py` compares the solver with a direct search over history-dependent plans. That search simulates each hidden start separately, without sets or memoisation, to a depth equal to the number of possible sets. Cases, with home reading 0 and every deterministic request menu: all pairs of distinct partial functions on 2 states (360 instances) and 3 states (38,304); all pairs of distinct partial injections on 3 states (10,659); all triples on 2 states (350). The reading maps are those with one or two readings, up to relabelling within a fiber. A further 20,000 random nondeterministic three-state instances also agree. Theorem 2(a) was asserted on every exhaustive instance, 2(c) on the equal-fiber strongly connected injective ones, and the one-command reset algorithm of 3(d) on 5,224 injective instances.
* `B2_check_reductions.py` compiles 400 random alternating machines (2 or 3 states, 1 to 3 cells) through the constructions for 3b, 3c and 3e'', and 295 of them through Theorem 4. All agree with direct play (71 won, 329 lost). Machines there need not halt; "continue forever" is compared directly.
* `B2_check_examples.py` checks both puzzles, the memory example, the 3SAT reduction on 300 random formulas, and the absence of delayed failures with three states and two commands.

Theorems 3(e), 3(f) and the silent-move remark were not machine checked. The checks support the proofs and do not replace them.

## 7. Prior work (checked by web search)

* [Chatterjee, Doyen, Henzinger and Raskin](https://arxiv.org/pdf/0706.2619) treat games of imperfect information by the knowledge-set construction, with downward-closed families, antichain fixed points and EXPTIME bounds. They state that reachability is EXPTIME-complete. De Wulf, Doyen and Raskin, *A lattice theory for solving games of imperfect information*, is the earlier antichain paper (found in search, not read). **Theorem 1 and the EXPTIME upper bound are instances of this theory.**
* [Rintanen](https://gki.informatik.uni-freiburg.de/papers/rintanen-icaps04.pdf) gives EXPSPACE for conformant planning and 2-EXP for partially observable planning, with *succinct* state descriptions. Our states are listed explicitly, which is one exponential lower.
* [Bonet](https://arxiv.org/pdf/1205.2659) reports Littman's results for explicitly listed deterministic POMDPs: zero-cost infinite-horizon policies are PSPACE-complete, and polynomial-length ones NP-complete. Rows e and e' are close relatives.
* [Martyugin](https://link.springer.com/article/10.1007/s00224-013-9516-6) proves careful synchronization of partial automata PSPACE-complete, even with two letters. Row f is the same kind of question with a different goal set. [Birget, Margolis, Meakin and Weil](https://cris.biu.ac.il/en/publications/pspace-complete-problems-for-subgroups-of-free-groups-and-inverse-3/) show that several automata problems stay PSPACE-complete for injective and inverse automata but are in NC for permutation automata. This matches the gap between rows c and e and the bijective collapse. In Theorem 4 exact reset restores hardness even for commuting bijections.
* Alternating simulation is the known-state version: both sides see the state, and the greatest fixed point is over pairs. Theorem 1 is that fixed point after replacing states by sets. This is a comparison, not a cited theorem.

No source stating Theorem 2(b,c), 3(d) or Theorem 4 was found. The search was short, so novelty is unverified.

## 8. What remains, and links to the notes

* Whether row d needs exponential dependence on `k`, and the complexity for a fixed number of commands, are open here.
* Requiring the same hidden state on every revisit to *every* reading, not just home, is not classified.
* No claim is made that the compiled commands can be built so that a blocked command is felt or is harmless. By `free_plate.md` finite partial injections have two-body realizations, but that note gives signed words: the player can also undo moves. Undo would be an extra command and needs separate treatment.
* Relation to the notes: the question is the "Next test" of `universal.md`. The finite belief test of `hidden_state.md` is the bounded-goal version of Theorem 1. `branch_back.md` and `branch_slots.md` explicitly leave open whether the player can choose a working branch; with branches as the commands, Theorems 1 to 3 decide that forward question. No proof here depends on a result from those notes, and `families.csv` has no entry for this problem.

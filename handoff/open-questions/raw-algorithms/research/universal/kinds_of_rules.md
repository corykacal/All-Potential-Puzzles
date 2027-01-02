# How many kinds of rules are there?

## The answer in plain words

A piece puzzle with two-position switches moves one switch at a time. It must stay inside a set of legal settings. That set is built from copies of a short list of small rules. One list of rules is at least as strong as another when it can build every rule of the other. How many kinds of lists there are depends on how building is allowed.

- **(a) Copies only, no hidden switches.** If a copy may use one switch twice (this allows "these two switches are equal"), this is the theory of strong partial clones. Finite lists fall into countably many kinds, because finite lists are countable. If a kind may be the closure of an infinite list, there are continuum many kinds (Schölzel, Theorem 7.1, building on Alekseev and Voronenko).
- **(b) Hidden switches allowed, with no condition on how they move.** This is Post's lattice. There are countably infinitely many kinds, all of them known. Pieces with three or more positions give continuum many (Yanov and Muchnik).
- **(c) Hidden switches that never get in the way.** The hidden completions of each visible setting are linked, and two visible settings one move apart share a hidden completion. Every play of the rule then lifts to a play of the machine. This is the faithful or structural building of Gopalan, Kolaitis, Maneva and Papadimitriou, and it is what the library's machines use. Finite lists fall into **countably infinitely many kinds** (Lean-accepted for "infinitely many"). There is an infinite ladder, "not all k switches are on", for k = 1, 2, 3, and so on. Each rung builds the rung below it and never the rung above. A second ladder of doubled rules lies inside all three large kinds at once. Whether the kinds of possibly infinite lists number continuum many is open.
- **The top of (c).** Three properties are kept by faithful building (written): every connected part of the legal settings is closed under majority (*componentwise bijunctive*), "x or y" never appears after gluing switches (*OR-free*), and "not both" never appears (*NAND-free*). A published theorem says that a list with none of the three properties builds every rule. If it holds in the form used here, the lattice has exactly three largest kinds below the top, and every other kind lies inside one of them. **This note found computed evidence that the published theorem may fail when every copy must sit on different switches.** The evidence is a fourth property, "each connected part is a median graph", that survived every search. See Partial work. So the top of the lattice is not settled. What is settled is that the three properties are kept, and that the top is reached from any list containing the rule "not all equal" together with "x or y" and "not both".
- **For a player.** In the componentwise bijunctive kind, the shortest play is the number of switches that differ. The greedy method "flip any switch that differs and may move" never gets stuck and is always shortest. In the OR-free kind, every connected part has one lowest setting, and switching off whatever may be switched off always reaches it. Two settings are connected exactly when they reach the same lowest setting. The NAND-free kind is the mirror image. Rules that build everything give every reversible puzzle, including reachability that is PSPACE-complete and shortest plays of exponential length.

Physical example. Plates that may not all be pressed at once ("not all k") form the ladder. A lock that needs k plates needs a rule about k plates. No arrangement of rules about fewer plates, with any number of hidden plates, does the job.

## Definitions

A relation on n switches is a set R of settings in {0,1}^n. A *formula* over a list L is a conjunction of copies R(p_1, ..., p_k) with R in L. Each place p_j is a switch or a constant 0 or 1 ("glued"), and **the switches of one copy are pairwise different**. The switches are visible x and hidden y. L *builds* R faithfully when some formula φ(x, y) satisfies:

1. R = {a : φ(a, y) for some y};
2. for each a in R, the set {y : φ(a, y)} is connected in the hypercube;
3. if a and b in R differ in one switch, some y has φ(a, y) and φ(b, y).

This is Definition 3.1 of [GKMP] (Definition 5 of the ECCC version), with constants, restricted to copies on different switches. `Builds` in proofs/RuleKinds.lean is exactly this notion. A *kind* is a class of lists that build each other.

Other notions: (a) drops hidden switches; (b) drops conditions 2 and 3. So every relation built in (c) is built in (b). Every separation in Post's lattice therefore separates kinds in (c).

## Results

### R1. Kept operations (Lean-accepted, `preserved`)
If an operation keeps every listed rule and keeps each constant, it keeps every relation the list builds. Only condition 1 is used.

### R2. The ladder (Lean-accepted, `ladder`, `ladder_not_top`)
Let N_k = "not all k switches are on". For k ≥ 1, N_{k+1} builds N_k by gluing one place to 1. N_k never builds N_{k+1}: the threshold operation "on when at most one of k + 1 arguments is off" keeps N_k (pigeonhole) and breaks N_{k+1}. No N_k builds "x or y", because "and" keeps N_k. So the kinds of the lists [N_k] form a strictly increasing infinite chain below the top. N_k is OR-free, not NAND-free and, for k ≥ 3, not componentwise bijunctive (computed, k = 3 to 5, lab/test_rule_kinds.py).

### R3. The doubled ladder (Lean-accepted, `twin_ladder`, `apart_kinds`)
Give every switch a twin that must agree with it. No two legal settings of a doubled rule differ in one switch, so a doubled rule is componentwise bijunctive, OR-free and NAND-free at once. The doubled N_k form a second strictly increasing chain, inside all three large kinds.

### R4. Kinds of finite lists are countable (written)
For each n there are finitely many relations on n switches, so finite lists are countable. With R2, the number of kinds of finite lists is exactly countably infinite. The same count holds in (a) and (b). The real difference between the notions is in the kinds of infinite lists. There, (a) has continuum many, (b) countably many, and (c) is open.

### R5. Building is transitive (written)
If L builds every relation of L', and L' builds R, then L builds R. Proof. Replace each copy R'(v) in the formula for R by the formula for R' on v and fresh hidden switches. Condition 1 holds because the fresh switches exist exactly when R'(v) holds. For condition 2, take two completions of a. Join their old hidden parts by a path of single moves. A single move changes one switch. That switch occupies at most one place of each copy, because the switches of a copy are different, so each affected copy's tuple changes in one place. Before the move, walk the fresh switches of that copy inside their connected fiber to a shared completion given by condition 3 for R'. Then make the move. At the end, walk each fiber to the target. Condition 3 is the same step applied to a visible move. Constants do no harm, because a glued place never changes. If one switch may fill two places of a copy, the step fails: a move changes two places of R' and condition 3 gives no shared completion. [Schwerdtfeger, Section 3.1] records this correction to [GKMP, Lemma 3.2].

### R6. The three properties are kept (written)
Let every listed rule have one of the properties. Then every built relation has it.

*OR-free.* R is OR-free exactly when: if a is in R, a_i = a_j = 1, and a − e_i and a − e_j are in R, then a − e_i − e_j is in R. (Fixing all other switches to a's values would otherwise give exactly {01, 10, 11}.) The legal settings of a formula keep this rule. A copy that contains switch i but not j sees a − e_i − e_j as a − e_i. A copy that contains both sees them in two different places and uses its own rule. Glued places never change. So "switch one off" is a terminating and locally confluent rewriting inside the legal settings. By Newman's lemma each setting has one lowest reachable setting. A move up from b to b + e_i is undone by a move down, so b and b + e_i have the same lowest setting. Therefore every connected part has exactly one minimal setting m, and m lies below every setting of the part. Now let R be built by φ, with a, a − e_i and a − e_j in R. Glue every other visible switch to its value in a. The glued formula builds the restriction R' on switches i and j, and R' contains 11, 01 and 10, which form one connected part. Under faithful building, connected parts of the legal settings map onto connected parts of R', one to one, because fibers are connected and visible moves lift. So one part of the glued formula covers 11, 01 and 10. Its minimum m projects below both 01 and 10, so it projects to 00. Hence 00 is in R'.

*NAND-free.* Exchange 0 and 1 on every switch.

*Componentwise bijunctive.* Call R cwb when every connected part is closed under coordinatewise majority. (i) If s, t, u lie in one part C and the majority of every triple of C lies in R, then the majority lies in C. Move s to t along a path in C. The majorities of (p, t, u) change one switch at a time, stay in R, and end at t. (ii) The cylinder of a cwb rule on different switches is cwb. (iii) An intersection of cwb sets is cwb. Triples of one part of R ∩ S lie in one part of R and one part of S, so the majority is in R ∩ S, and (i) places it in the same part. (iv) A faithful projection of a cwb set is cwb. Lift the triple into one part of the formula's legal settings, take the majority there, project, and apply (i).

### R7. What is known about the top (known, not reproved here)
[GKMP, Theorem 2.7] (Theorem 3 of the ECCC version): if a list is not tight, every relation is faithfully built from it. The proof (Lemma 2) gets "x or y" and "not both" from the list by gluing, then the mixed two-clause by resolution with a fresh switch. It then expands a distance, isolates a path of length r + 2 between settings at distance r, reduces to paths of length 4 on three switches, and builds the three-clauses with a "protected OR" gadget of Hearn and Demaine that has five hidden switches. The proof was read only as a summary. As summarized, no copy uses a switch twice. [Schwerdtfeger] proves that with repeated switches the boundary is "safely tight". That is, each property must also hold after identifying switches.

Consequences if R7 holds in this convention (written, conditional). There are exactly three largest kinds below the top: cwb, OR-free and NAND-free. Each is kept (R6). Adding any rule outside one of them gives a non-tight list, because cwb contains "x or y" and "not both", and OR-free contains "not both" and "not all three". Every kind other than the top lies inside one of the three. The three are pairwise incomparable. "Not all three" is only OR-free, "x or y or z" is only NAND-free, and (x or y) and not (y and z) is only cwb (computed).

### R8. Computed (range stated)
- "x or y" and "not both" build x → y with one hidden switch. "Not all equal" (on three switches), "x or y" and "not both" build "x or y or z" with two hidden switches. The formula is checked by `faithful` (lab/test_rule_kinds.py).
- Among the 16 rules on three switches that are not cwb (counted up to the order of the switches), exactly 5 build "x or y or z" together with "x or y", "not both" and x → y using at most two hidden switches. They are "not all equal", {000, 010, 110, 001, 101, 111}, the two mixed three-clauses, and "x or y or z". "Not all three" does not within that bound.
- Closure of {P, "x or y", "not both"}, where P = {000, 100, 110, 111, 011} is the path of length 4: all rules on at most three switches reachable with at most two hidden switches per step, reusing every rule built so far. The result has 90 rules up to order, contains all 8 sign variants of P, and does not contain "x or y or z". Its 10 rules that are not cwb are paths and squares with pendant edges.
- A search with three hidden switches from that closure for "not all equal" stopped at its limit of 2,000,000 states without an answer.

### R9. Things (c) separates that Post's lattice does not (written)
With constants alone, faithful building gives only subcubes, so "x = y" = {00, 11} is not built, although Post puts it in the bottom co-clone. "x ≠ y" builds "x = y" (hidden z with x ≠ z and z ≠ y, one completion each). Identifying switches is not free in (c).

## What it means for a player
- **Componentwise bijunctive rules** ([GKMP, Lemma 8]). Within a connected part the shortest play flips each differing switch once. Greedy flipping never gets stuck, so it decides reachability and finds a shortest play in at most n moves. Every closed play shrinks through squares, because a median set is a median graph.
- **OR-free rules** (R6, [GKMP, Lemma 9]). Each part has one lowest setting, reached by switching off anything that may be switched off, in any order. Two settings are connected exactly when their descents end at the same setting. A play then has at most as many moves as the two settings have switches on. Shortest plays are NP-hard to find unless the list is also Horn-free, by [Mouawad and others, Theorem 1]. P for "navigable" lists (cwb, OR-free and Horn-free, or NAND-free and dual-Horn-free), NP-complete for tight lists that are not navigable, PSPACE-complete otherwise.
- **NAND-free rules.** The mirror image, with one highest setting.
- **Top.** Reachability is PSPACE-complete and shortest plays can be exponentially long [GKMP, Theorems 2.9 and 2.10]. Every reversible puzzle is built, by proofs/UniversalPuzzle.lean.

So, conditional on R7, either the rules fall into one of three kinds and every puzzle has a greedy certificate of reachability with plays of linear length, or they build every reversible puzzle.

## Sources and how each was read
- [GKMP] Gopalan, Kolaitis, Maneva, Papadimitriou, https://arxiv.org/abs/cs/0609072. Definition 2.5, Definition 2.6 and Theorems 2.7 to 2.10 were read on ar5iv, where the page ends in Section 3. The ECCC version https://eccc.weizmann.ac.il/report/2006/094/revision/1/download (Definition 5, Lemmas 1, 2, 8 and 9) was read only as a summary.
- [Schwerdtfeger] https://arxiv.org/abs/1312.4524. Definition 4 (safely), Definition 9 (tight, safely tight, CPSS) and the remark that GKMP Lemma 3.2 holds only without repeated variables were read on ar5iv. Example 10 and the corrected lemma were not reached. Thesis https://arxiv.org/abs/1510.06700, Definition 2.1.3, read.
- [Mouawad and others] https://arxiv.org/abs/1404.3801. Theorem 1 and Definition 3 were read on ar5iv.
- [Schölzel] Dichotomy on intervals of strong partial Boolean clones, https://arxiv.org/abs/1401.5665. Theorem 7.1 was read. Alekseev and Voronenko, Discrete Math. Appl. 4 (1994) 401-419, were read only as cited there.
- Lagerkvist and Nordh, uniqueness quantification, https://arxiv.org/abs/1906.07031, abstract only. Post's lattice, Yanov and Muchnik, and Schnider and Weber (https://arxiv.org/abs/2307.03446) are from memory and from index/known.md, unchecked here.

## Partial work
1. **Does a non-tight list build everything when copies use different switches?** (unchecked, possibly contradicts the library's citation of [GKMP] in index/known.md `solution_graphs`). Candidate invariant MG: "each connected part of the legal settings, as a graph, is a median graph". All 90 rules of the closure in R8 are MG. The 6 rules on three switches that are not cwb and missing from it are not MG. 20,000 random conjunctions of 2 to 7 copies of P variants, "x or y", "not both" and x → y on 5 switches were all MG (computed). Draft argument for projection: quotienting a median graph by whole Θ-classes gives a median graph, and hidden switches label unions of Θ-classes. Conjunction is the open step. If MG is kept, then cwb is not a largest kind, because MG strictly contains it (P is MG and not cwb), and R7 fails in this convention. Next step: test exhaustively on 4 switches whether two MG sets can meet in a non-MG set, and write out the five-switch protected-OR gadget of [GKMP] and check it with `faithful`.
2. **Continuum?** Whether (c) has continuum many kinds of infinite lists is open. Next step: see whether doubling rules (R3) carries the continuum of strong partial clones [Schölzel] into (c). Unique hidden completions are the obstacle.
3. **No constants.** 0-valid, 1-valid and complement-closed are also kept (written sketch: the witness 0, the witness 1, the complemented witness). The full list of largest kinds without constants is open.
4. **Exact map of kinds on three switches.** lab/rule_kinds.py has `profile` (kept properties) and `closure` (bounded search). A full map was not run. Each closure took up to about two minutes.

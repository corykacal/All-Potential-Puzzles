# Entries for the index: kinds of rules

## index/theorems.md

### rule_ladder
- status: lean
- where: proofs/RuleKinds.lean `ladder`, `ladder_not_top`, `preserved`; research/universal/kinds_of_rules.md
- says: Under faithful building with glued places and copies on different switches, "not all k + 1 switches are on" builds "not all k", never the reverse, and no rung builds "x or y". So the kinds of rule lists form an infinite chain below the top.
- for: M limit
- limits: Says nothing about the number of kinds of infinite lists.

### twin_ladder
- status: lean
- where: proofs/RuleKinds.lean `twin_ladder`, `apart_kinds`
- says: Doubling every switch with a twin that must agree gives rules in which no two legal settings differ in one switch. They are componentwise bijunctive, OR-free and NAND-free at once, and they still form a strictly increasing infinite chain.
- for: M limit

### kept_kinds
- status: written
- where: research/universal/kinds_of_rules.md R5, R6
- says: Faithful building with copies on different switches is transitive. It keeps each of componentwise bijunctive, OR-free and NAND-free. In an OR-free machine every connected part has one lowest setting, reached by switching off whatever may be switched off.
- for: M cost
- limits: Fails when one switch may fill two places of a copy ([Schwerdtfeger, Section 3.1]).

## index/known.md

### strong_partial_clones
- cite: Schölzel, Dichotomy on intervals of strong partial Boolean clones, https://arxiv.org/abs/1401.5665
- says: For each total Boolean clone C, the strong partial clones with total part C are finitely many or continuum many. They are finitely many exactly when C contains M ∩ T0 ∩ T1 or S ∩ T0 ∩ T1 (Theorem 7.1). Continuum results go back to Alekseev and Voronenko (1994).
- read: theorem 7.1; Alekseev and Voronenko only as cited
- gives: Rule lists joined by copies alone, with no hidden switches, have continuum many closed kinds.
- for: limit

### shortest_flips (addition)
- says (add): Theorem 1. Shortest plays are in P for navigable lists (componentwise bijunctive, or OR-free and Horn-free, or NAND-free and dual-Horn-free), NP-complete for tight lists that are not navigable, and PSPACE-complete otherwise (Definition 3).

## index/lean.csv
RuleKinds.lean,"preserved; ladder_up; ladder_strict; ladder_not_top; ladder; twin_up; twin_strict; twin_not_top; twin_apart; apart_kinds; twin_ladder; main_theorem","Faithful building keeps kept operations; the rules 'not all k on' and their doubled forms give two infinite chains of kinds below the top"

## index/dead_ends.md

### small_gadget_search_for_top
- tried: Reach "x or y or z" from the path of length 4 plus two-clauses by searching formulas with at most two hidden switches (reusing everything built) or three hidden switches.
- fails: The closure stops at 90 rules on three switches, and the three-switch search ran out at 2,000,000 states. The published gadget uses five hidden switches.
- instead: Write the gadget by hand and check it with `faithful` in lab/rule_kinds.py.

## research/open_questions.md

| Question | Why it matters | First step |
|---|---|---|
| Does a list that is not tight build every rule when every copy sits on different switches? The median-graph property of connected parts survived every search. | It decides whether the top of the lattice of kinds has three largest kinds (componentwise bijunctive, OR-free, NAND-free), or whether componentwise bijunctive must be replaced by a larger kind. It may contradict the use of [GKMP] in `solution_graphs`. | Test exhaustively on four switches whether two median-graph sets meet in a non-median-graph set. Write out the protected-OR gadget of [GKMP] and check it. |
| Are there continuum many closed kinds under faithful building? | It separates faithful building from Post's lattice (countable) the way copies alone are separated (continuum). | Try to carry Schölzel's continuum families into faithful building by doubling switches. |
| What are the largest kinds without glued places? | Machines without fixed parts. | Start from 0-valid, 1-valid and complement-closed, which are kept. Test whether a list outside all of these and the three kinds builds the constants. |

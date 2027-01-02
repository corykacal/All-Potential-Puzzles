# Filing many_hands

| File here | Place |
| --- | --- |
| `research/many_hands.md` | `research/bars/many_hands.md` |
| `proofs/ManyHands.lean` | `proofs/ManyHands.lean`, joined after `Unwind.lean` |
| `lab/many_hands.py`, `lab/test_many_hands.py`, `lab/many_hands_search.cpp` | `lab/` |

The id `many_hands` is taken in `index/known.md`, so the entries below use other ids.

## (a) index/theorems.md

### hands_at_once
- status: lean
- where: proofs/ManyHands.lean `quickest` `greedy_rule` `rounds_are_chains` `extra_steps_never_help` `with_hands` `round_iff`; research/bars/many_hands.md
- says: Let parts on any tracks have rules on one or two parts, and let a round make several steps that can be exchanged. In each kind of play one play has both the fewest steps and the fewest rounds. Unwind and make every step as early as possible. The number of rounds is the longest chain of steps of which each disturbs the next. Leaving out the extra steps of any play of the kind never costs a round or a hand. With h hands at most (n + (h-1)D)/h rounds are needed, where n and D are the least numbers of steps and rounds.
- limits: Within one kind. All steps take the same time and each step of a round must be possible alone.
- for: A cost
- needs: unwind

### helpful_together
- status: lean
- where: proofs/ManyHands.lean `corners_middle` `together_cube` `together_fastest`; research/bars/many_hands.md
- says: If every contact blocks only a corner, all helpful steps that are legal now can be made at once, and doing so in every round is fastest among all plays, also among those with detours. The number of rounds is the longest chain of waits, with at most one wait for each contact.
- limits: Lean covers unlimited hands. The chain of waits and the version for h hands are written.
- for: M cost
- needs: corner_contacts

### hands_as_machines
- status: written
- where: research/bars/many_hands.md; lab/many_hands.py
- says: Puzzles with two places per bar and rules on pairs, solved by h hands, are the same problem as planning unit jobs with precedence on h equal machines. The fewest rounds are easy to find for unlimited hands and for two hands, an open problem for three, and NP-complete when h is given with the puzzle.
- limits: The results about planning are cited.
- for: cost limit
- needs: helpful_together

### no_order_for_all_hands
- status: written
- where: research/bars/many_hands.md; lab/test_many_hands.py
- says: A machine of 12 two-place bars has no order of its steps that is best for two and for three hands. Another with 12 bars has no list of priorities that is best for three and for four hands. Up to eight steps one order serves every number of hands (complete search).
- limits: The least number of steps is between 9 and 12.
- for: limit example

### detour_saves_rounds
- status: written
- where: research/bars/many_hands.md; lab/many_hands.py; lab/many_hands_search.cpp
- says: The fewest rounds with h hands among the shortest solutions are less than h times the fewest rounds among all solutions, and no smaller constant works. For two hands the two first differ for bars with 3 and 6 places, with 6 against 5 rounds.
- limits: The smallest machine rests on a complete search over straight bars with rules on one and two bars, measured by the number of all poses.
- for: cost bound example

## (b) index/lean.csv

ManyHands,quickest extra_steps_never_help with_hands rounds_are_chains together_fastest,In each kind of play one play has both the fewest steps and the fewest rounds when several parts move at once; extra steps never help for any number of hands; with corner contacts all helpful steps at once are fastest,Unwind,A cost

## (c) research/families.csv

hands_at_once,Fewest steps and fewest rounds in one play,bars/many_hands.md,One kind of play,motion,parts on tracks with rules on one or two parts,move several parts by one exchangeable step each,whole list of steps,find a quickest play of the same kind,steps and rounds,lean,one play is best for both and its rounds are the longest chain of steps that disturb each other,within one kind and steps of equal duration,unwind helpful_together
helpful_together,All helpful steps at once,bars/many_hands.md,Corner contacts: all helpful steps at once,motion,straight bars whose contacts block corners,make every legal step toward the goal in one round,full pose,reach a goal pose,rounds,lean,no play with any detours is faster with unlimited hands,chain formula and limited hands are written only,corner_contacts hands_at_once
no_order_for_all_hands,No order of moves is best for every number of hands,bars/many_hands.md,No order is best for every number of hands,motion,twelve bars with two places,move up to h bars at once,full pose,bring every bar to its other place,rounds,proof,two and three hands need different orders and three and four hands need different priorities,least number of bars lies between nine and twelve,hands_at_once
detour_saves_rounds,A longer solution that is quicker for two hands,bars/many_hands.md,Different kinds of solution,motion,two bars with three and six places and two blocked pairs,move one or both bars by one place,full pose,reach a goal pose,steps against rounds,proof,six steps take six rounds while eight steps take five and the ratio tends to the number of hands in a family,smallest machine by complete search for straight bars,hands_at_once helpful_together

## (d) index/known.md

### normal_cube_paths
- cite: Abrams, Ghrist, State complexes for metamorphic robots, conference version, https://www2.math.upenn.edu/~ghrist/preprints/wafr2002.pdf
- says: Each homotopy class of paths in a state complex contains a unique normal cube path, which uses the largest cubes as early as possible, and it is time-minimal in its class (Theorem 3). Normal cube paths are due to Niblo and Reeves.
- read: theorems
- gives: The fewest rounds inside one kind.
- limits: No statement about the number of steps or about a limited number of hands.
- use: See `hands_at_once`.
- for: A cost
- where: research/bars/many_hands.md

### unit_jobs
- cite: Nederlof, Swennenhuis, Wegrzycki, Makespan scheduling of unit jobs with precedence constraints, https://arxiv.org/abs/2208.02664
- says: Planning n unit jobs with precedence on m machines is NP-complete when m is given (Ullman 1975), polynomial for two machines (Fujii and others 1969, Coffman and Graham 1972) and open for three.
- read: introduction and related work
- gives: The cost of finding the quickest play with h hands for two-place bars.
- use: See `hands_as_machines`.
- for: cost limit
- where: research/bars/many_hands.md

### busy_hands
- cite: Graham, Bounds for certain multiprocessing anomalies, 1966, https://ia801900.us.archive.org/27/items/bstj45-9-1563/bstj45-9-1563_text.pdf
- says: A plan that never lets a machine rest needlessly takes at most 2 - 1/m times the best time on m machines.
- read: known result, the bound is proved again in the note
- gives: Two players who never rest needlessly lose at most half.
- for: cost bound
- where: research/bars/many_hands.md

## (e) research/README.md, topic table

| How much faster is a puzzle solved with several hands? | [Many hands](bars/many_hands.md) · [Checker](../lab/test_many_hands.py) |

## (f) research/open_questions.md

| [Puzzles for several hands](bars/many_hands.md) | One play of each kind is best for steps and rounds (`hands_at_once`), and no order of 12 steps need be best for two and three hands (`no_order_for_all_hands`). | (cost) Find the least number of steps, between 9 and 12, for which no order is best for all numbers of hands. Decide whether one list of priorities always serves two and three hands. Ask whether shortest solutions can take hR - 2 rounds when the quickest solution takes R. |

## (g) index/dead_ends.md

### one_order_for_all_hands
- tried: Find one order of steps that is best for every number of hands.
- why: It exists for all orders of at most eight steps and fails at twelve, already for two and three hands.
- where: research/bars/many_hands.md
- instead: `with_hands`. Any play that never lets a hand rest needlessly stays within 2 - 1/h of the best.
- for: cost

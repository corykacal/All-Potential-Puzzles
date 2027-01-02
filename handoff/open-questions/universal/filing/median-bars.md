# Filing sheet for median_bars (draft, unfinished)

State: program works (lab/median_bars.py). Lean file in progress. Results so far, all with complete proofs unless marked:
1. Essential contacts: for a chosen set of bars the needed contacts are exactly the pairs of disjoint half-spaces H, K on different bars with no half-space strictly between H and the complement of K. They suffice (Lean `essential_enough`) and the two bars must touch in every rule list on pairs (Lean `must_touch`).
2. Bars in given directions carry the graph without extra bars exactly when essential contacts join bars of different directions. Free choice of bars: colour the walls so that every half-space has at most one essential partner of its own colour. Trees: k directions suffice iff the largest degree is at most 2k. NP-complete for two directions when the contact list is the input (defective colouring).
3. Fewest relay bars for given bars = least over the splits into two sides of the number of interval schedules that settle all contacts inside a side. For two-place bars this is the boxicity of the graph of pairs that are free to move together.
4. Every tree needs at most two relays. A tree with 26 vertices needs two. In a product the numbers add, and m stars with five tips need exactly m.
5. Relay steps are extra: between the two sides of a settled contact the relay has to move, so only the visible moves keep their number.

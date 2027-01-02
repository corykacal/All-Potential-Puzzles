# Rows to file for puzzles with hidden parts

Each Lean file needs `proofs/HiddenDefs.lean` in front. The rows for fair boxes are in [fair_boxes.md](fair_boxes.md).

## index/lean.csv

```
HiddenDefs,,Shared definitions for puzzles whose solver cannot see everything,,B
PriceOfHiding,one_list hidden_iff_open list_bound Tree.lower,Without traps and with a visible goal a hidden puzzle can surely be won exactly when every possible start can be solved in the open; one list of at most min 1 D + ... + min n D pushes serves all starts,HiddenDefs,B cost
LearnLayout,feel_learns one_list_solves silent_list_long silent_learning_long stairs_need,One fixed list of polynomial length works out every reversible box with at most N states when blocked pushes are felt; with silent blocks a fixed list can need 2^n pushes for 8n+8 states; one-way staircases need d^n + n - 1,HiddenDefs,B bound
BlindLists,blind_iff_bump single_stops equal_shares prime_states knob_two_stops,A reversible puzzle can be solved blind exactly when the goal is in reach and every two states can be steered to the two sides of a stop; with a prime number of states one stop is enough,HiddenDefs,B
HiddenBox,transfer same_wins cant_tell hidden_box dial_box no_leak told_soon long_alike,One closed box with covered switches hides every set of rules on N positions and shows no more than the puzzle itself if nothing jams,HiddenDefs PlatesOnRods OneLatch,B M
ShakenBox,sure_iff loose_iff two_exits feeling_needed settling fiddling paired_fiddling,When careful play wins although loose hidden parts move after every push; random pushing opens a reversible box in at most d n (n+1)/2 pushes on average,HiddenDefs,B bound
WallsByTouch,tour_price tour_price_three few_walls arms_exact arms_two_exact,A maze with E passages and N rooms and invisible walls costs at most E+N-3 pushes for N at least 3 and some mazes need that; with k walls and an open way of length L at most k(2L-1)+L,HiddenDefs,B bound
Windows,coarsest same_plan one_list one_list_free wins_iff,In a reversible box with felt blocks one fixed list finds the state up to what can ever be noticed; exact law for surely stopping in a goal that is not visible,HiddenDefs,B O
```

## Still to write

Rows for `index/theorems.md`, `research/families.csv`, `index/known.md` and `research/README.md`. The sources are listed in the header of each Lean file and in the working notes.

# How to merge the long_plays folder

Files. Nothing existing is replaced.

* `research/long_plays.md` and its picture `research/long_plays.svg` (suggested area: `gates`, next to `three_positions.md`)
* `lab/long_plays.py`, `lab/test_long_plays.py` (standard library, under one second), `lab/long_plays_search.cpp` (complete search, any C++ compiler)
* `proofs/LongPlays.lean` (needs `PairGates.lean`), `proofs/ContactChain.lean` (needs `PairGates.lean` and `LongPlays.lean`)

Audit, all with standard axioms only:

~~~console
bash leancheck.sh proofs/LongPlays.lean PairGates.lean                          44 theorems
bash leancheck.sh proofs/ContactChain.lean PairGates.lean proofs/LongPlays.lean  19 theorems
~~~

## (a) index/theorems.md

~~~
### two_places_distance
- status: lean
- where: proofs/LongPlays.lean `two_places`; research/long_plays.md
- says: If every bar has two places and all rules concern pairs of bars, connected poses are exactly as many moves apart as there are bars that stand differently, so at most n.
- for: M cost bound
- needs: PairGates

### rings_length
- status: lean
- where: proofs/LongPlays.lean `rings_path` `rings_distance` `rings_length` `rings_choice`; research/long_plays.md
- says: n bars with places 0, 1, 2, where bar i may be at 1 only if bar i-1 is at 2 and all earlier bars are at 0, have exactly 2^(n+1)-1 legal poses. They form one track, and the shortest play from all out to only the last bar in has exactly 2(2^n-1) moves.
- limits: All pairs of bars touch. A player can only go on or turn back.
- for: M cost bound
- needs: PairGates

### contact_chain
- status: lean
- where: proofs/ContactChain.lean `chain_path` `chain_length`; research/long_plays.md
- says: n bars with five places in which every bar touches only its two neighbors have one track of 2^(n+2)-3 poses, and the shortest play from all at 0 to only the last bar at 4 has exactly 4(2^n-1) moves.
- limits: Ideal guided bars and whole steps. No layout in space is given.
- for: M cost bound
- needs: PairGates rings_length

### four_contacts
- status: written
- where: research/long_plays.md; lab/test_long_plays.py
- says: With at most three places per bar and at most four contacts per bar, 2n-2 bars have a shortest play of exactly 3*2^n-2n-2 moves for every n from 2 on.
- for: M cost bound
- needs: rings_length

### long_play_bound
- status: written
- where: research/long_plays.md; lab/test_long_plays.py
- says: With k at least 3 places per bar and rules on pairs, every shortest play has at most 3(k(k-1))^(n/2) moves, and 2*ceil(k/2)^n-2 moves do occur. For three places the growth rate lies between 2 and 2.31.
- limits: The exact rate is open. Complete searches give the largest distances 2, 6, 14, 30 for one to four bars of three places, which the rings reach.
- for: M cost bound
- needs: rings_length

### box_pieces
- status: written
- where: research/long_plays.md; lab/test_long_plays.py
- says: A connected region of a machine with k places per bar and rules on pairs, cut by a box that excludes at least one place, falls into at most (k-1)^n pieces. For two places it stays connected and for three places 2^n is attained.
- for: M bound
~~~

## (b) index/lean.csv

~~~csv
LongPlays,two_places rings_path rings_distance rings_length rings_choice,Two places per bar give distance at most n and the rings with three places have one track and a shortest play of exactly 2(2^n-1) moves,PairGates,M cost bound
ContactChain,chain_path chain_length,Bars with five places that touch only their neighbors have one track and a shortest play of exactly 4(2^n-1) moves,PairGates LongPlays,M cost bound
~~~

## (c) research/families.csv

~~~csv
long_plays,Exponential plays from pair contacts,long_plays.md,The legal poses can be numbered,motion,n bars with three places and rules on pairs,move one bar by one place,all bar places,only the last bar in,number of moves,lean,one track of 2^(n+1)-1 poses and a shortest play of exactly 2(2^n-1) moves,every two bars touch and nothing is built,greedy_bars three_position_hard
contact_chain,Exponential plays when bars touch only neighbors,long_plays.md,Every bar touches only its neighbors,motion,n bars with five places in a row,move one bar by one place,all bar places,only the last bar at place four,number of moves,lean,one track of 2^(n+2)-3 poses and a shortest play of exactly 4(2^n-1) moves,ideal guided bars and no layout in space,long_plays
four_contacts,Rings with witnesses,long_plays.md,Three places and at most four contacts,motion,n rings with n-2 two-place witnesses,move one bar by one place,all bar places,only the last ring in,number of moves,proof,at most four contacts per bar and exactly 3*2^n-2n-2 moves,no planar layout is claimed,long_plays
long_play_bound,How long a shortest play can be,long_plays.md,How long can it be?,motion,n bars with k places and rules on pairs,move one bar by one place,all bar places,connect two poses,largest distance,proof,at most 3(k(k-1))^(n/2) moves and growth rate between 2 and 2.31 for three places,the exact rate is open,long_plays greedy_bars
long_play_records,Longest machines with few bars,long_plays.md,Exact values (computed),motion,one to four bars with three places,move one bar by one place,all bar places,connect two poses,largest distance,census,the largest distances are 2 6 14 30 and 10 and 16 for two bars with four and five places,complete search up to four bars only,long_play_bound
wrong_turns,Long plays with many dead ends,long_plays.md,Wrong turns,motion,rings with extra bars of three places,move one bar by one place,all bar places,only the last ring in,number of dead ends,proof,a tree of poses with 2^(n-1) short dead ends for n bars or any chosen number of exponentially long ones,says nothing about how people play,long_plays
~~~

## (d) index/known.md

~~~
### gray_code_puzzles
- cite: Chinese rings, Spin-Out and the Crazy Elephant Dance, The Mathematical Gazette, https://www.cambridge.org/core/journals/mathematical-gazette/article/chinese-ring-puzzle-the-crazy-elephant-dance-puzzle-the-bspinout-puzzle-and-gray-codes/37D48DF58EBEAD490A2D1E7F4E824C5B
- says: The states of these puzzles follow a Gray code and their graphs are paths, so shortest solutions are exponentially long.
- gives: The track used in rings_length. Conditions on pairs of parts with a middle place are not treated there.
- for: M cost
- where: research/long_plays.md

### ziggu_puzzles
- cite: Goertz and Williams, The Quaternary Gray Code and Ziggu Puzzles, https://drops.dagstuhl.de/storage/00lipics/lipics-vol366-fun2026/html/LIPIcs.FUN.2026.22/LIPIcs.FUN.2026.22.html
- says: Puzzles of pieces joined in a row by mazes have shortest solutions of 6*2^n-3n-5 states with n-1 mazes and longest ones of (3^(n+1)-1)/2 states.
- gives: A physical example of exponential length with contacts along a line. Compare contact_chain.
- for: M cost
- where: research/long_plays.md

### snakes_in_complete_powers
- cite: Wojciechowski, On the length of snakes in powers of complete graphs, https://math.wvu.edu/~jwojciec/research/26gsna3.pdf
- says: Induced cycles in the d-th power of the complete graph on n points can have length at least a constant times n^(d-1).
- gives: The comparison for long_play_bound. Conditions on pairs exclude such lengths for three places.
- for: bound
- where: research/long_plays.md
~~~

The entry `solution_graphs` already covers Gopalan and coauthors. Add to its `says`: conditions on pairs of two-valued variables give distance equal to the number of differing variables.

## (e) Line for the topic table of research/README.md

~~~
| How long can a puzzle be when parts touch only in pairs? | [Long plays](long_plays.md) · [Lean for the rings](../proofs/LongPlays.lean) · [Lean for the chain](../proofs/ContactChain.lean) · [Checker](../lab/test_long_plays.py) |
~~~

## (f) research/open_questions.md

~~~
| [The longest play with three places per bar](long_plays.md) | The rings need exactly 2(2^n-1) moves. Nothing longer exists for up to four bars, and the growth rate is at most 2.31 per bar. | (M bound) Prove that the rings are longest, or find a longer machine. For five bars every place of every bar would have to forbid something, which shortens the search. |
| [Chains with three or four places](long_plays.md) | Bars that touch only their neighbors can need 4(2^n-1) moves when they have five places. With three places complete search gives 2, 6, 12, 18 for one to four bars, with four places 3, 10, 24 for one to three. | (M bound) Decide whether the length is exponential for four places and polynomial for three. |
| [A layout for the chain](long_plays.md) | The contact plan is a path and each pair of neighbors has one window with 13 open cells of 25. | (M) Design guides and windows for five bars and check the swept volumes. |
~~~

In `three_positions.md` the paragraph "Long solutions" can end with: "An explicit family with an exact length is in [long plays](long_plays.md)."

## (g) index/dead_ends.md

~~~
### shorter_guards
- tried: Keep the rings but let each place forbid only one place of another bar, for instance "bar i-1 is not out" in place of "bar i-1 is in".
- why: The track gets short cuts. With three bars the distance falls from 14 to 6.
- where: research/long_plays.md
- instead: rings_length, where a bar at half names the exact place of every earlier bar, or contact_chain.
- for: M cost

### product_of_long_plays
- tried: Multiply two lengths by letting a fast machine run between any two moves of a slow one, to show that the growth rate has a limit.
- why: While the fast machine runs the slow one must stand still, also with bars half way. Conditions on pairs hold a bar at 0 or 2 by forbidding 1, but they cannot hold it at 1 without forbidding both 0 and 2, which needs a bar that knows the pose.
- where: research/long_plays.md
- instead: Theorem 3 there, which adds one bar at a time.
- for: cost bound
~~~

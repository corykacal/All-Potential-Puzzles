# How to merge the longest_plays folder

Files. Nothing existing is replaced.

* `research/longest_plays.md` goes to `research/bars/longest_plays.md`, next to `long_plays.md`. Its links are written for that place.
* `lab/longest_plays.py`, `lab/test_longest_plays.py` (standard library, about one second)
* `proofs/ShortPlays.lean` (needs `PairGates.lean` and `LongPlays.lean`), `proofs/LongestPlays.lean` (needs these and `ShortPlays.lean`)

Audit, standard axioms only:

~~~console
bash leancheck.sh proofs/ShortPlays.lean PairGates.lean LongPlays.lean                          17 theorems
bash leancheck.sh proofs/LongestPlays.lean PairGates.lean LongPlays.lean proofs/ShortPlays.lean  49 theorems
~~~

## (a) index/theorems.md

Replace the entry `long_play_bound` by the first entry below and add the others.

~~~
### long_play_bound
- status: lean
- where: proofs/LongestPlays.lean `longest_play` `three_exact`; research/bars/longest_plays.md; lab/test_longest_plays.py
- says: With k at least 3 places per bar and rules on pairs, every shortest play of n bars has at most 2(k-1)^n-2 moves. For three places the largest distance is exactly 2(2^n-1), which the rings reach.
- limits: For k at least 4 the bound is not known to be reached. The growth rate in n lies between ceil(k/2) and k-1.
- for: M cost bound
- needs: rings_length

### short_play_cells
- status: lean
- where: proofs/ShortPlays.lean `near_play` `short_play`; research/bars/longest_plays.md
- says: If every bar crossed the same gap last at two times of a play, or crosses it first if it has not moved, then the two poses are at most n moves apart. So with g gaps per bar a shortest play has fewer than (n+1)g^n moves, for every g from 1 on.
- limits: Lean has places in a row. For bars on any finite connected graphs with e_i edges the note proves (n+1)e_1...e_n in writing.
- for: M cost bound
- needs: PairGates LongPlays

### four_places_longer
- status: written
- where: research/bars/longest_plays.md; lab/longest_plays.py `four_places`; lab/test_longest_plays.py
- says: With four places per bar and rules on pairs some machine of n bars has one single track of poses and a shortest play of exactly (n+4)2^(n-1)-2 moves.
- limits: The largest distance for four places is known only for up to three bars, where it is 3, 10 and 28. Four bars can need 70 moves. The growth rate lies between 2 and 3.
- for: M cost bound
- needs: long_play_bound
~~~

## (b) index/lean.csv

~~~csv
LongestPlays,longest_play three_exact,With g+1 places per bar and g at least 2 every shortest play of n bars has at most 2g^n-2 moves and for three places 2(2^n-1) is the exact maximum,PairGates LongPlays ShortPlays,M cost bound
ShortPlays,near_play short_play three_places,Poses at which every bar crossed the same gap last are at most n moves apart so a shortest play has fewer than (n+1)g^n moves,PairGates LongPlays,M cost bound
~~~

## (c) research/families.csv

Replace the rows `long_play_bound` and `long_play_records`, and add the last two.

~~~csv
long_play_bound,How long a shortest play can be,bars/longest_plays.md,The theorem,motion,n bars with k places and rules on pairs,move one bar by one place,all bar places,connect two poses,largest distance,lean,at most 2(k-1)^n-2 moves and exactly 2(2^n-1) for three places,for four or more places the exact maximum is open,long_plays greedy_bars
long_play_records,Longest machines with few bars,bars/longest_plays.md,A table,motion,up to three bars with up to seven places,move one bar by one place,all bar places,connect two poses,largest distance,census,3 10 28 for one to three bars with four places and 2 6 10 16 23 32 for two bars with two to seven places,four bars with four places need at least 70 moves and the maximum is open,long_play_bound
four_places_longer,Longer plays with a fourth place,bars/longest_plays.md,Four places,motion,n bars with four places and rules on pairs,move one bar by one place,all bar places,reach the end of one track,number of moves,proof,one track of (n+4)2^(n-1)-1 poses,growth rate for four places lies between 2 and 3,long_play_bound long_plays
branched_track_bound,Shortest plays on branched tracks,bars/longest_plays.md,The theorem,motion,n parts on finite connected graphs with rules on pairs,move one part along one edge,all places,connect two poses,largest distance,proof,at most (n+1) times the product of the numbers of edges,sharp only up to constants in the cases known,long_play_bound
~~~

## (d) index/known.md

~~~
### list_recolouring
- cite: Cambie, Cames van Batenburg, Cranston, van den Heuvel, Kang, Reconfiguration of List Colourings, https://arxiv.org/abs/2505.08020
- says: In a connected graph with maximum degree at least 3 and lists longer than the degrees, any two colorings that are not frozen are joined by a number of single changes of order the square of the number of vertices.
- gives: A case of conditions on pairs with short plays. Values may jump, and arbitrary conditions on pairs are not covered.
- for: cost bound
- where: research/bars/longest_plays.md
~~~

In `snakes_in_complete_powers` change `gives` to: The comparison for long_play_bound. For a fixed number of places and many bars, conditions on pairs exclude such lengths.

## (e) Line for the topic table of research/README.md

Replace the line for long plays:

~~~
| How long can a puzzle be when parts touch only in pairs? | [The exact maximum for three places](bars/longest_plays.md) · [Long plays](bars/long_plays.md) · [Lean for the maximum](../proofs/LongestPlays.lean) · [Lean for the rings](../proofs/LongPlays.lean) · [Lean for the chain](../proofs/ContactChain.lean) · [Checker](../lab/test_longest_plays.py) |
~~~

## (f) research/open_questions.md

Remove the row "The longest play with three places per bar". It is answered. Add:

~~~
| [The longest play with four places per bar](bars/longest_plays.md) | Three places give exactly 2(2^n-1) moves. Four places give at least (n+4)2^(n-1)-2 and at most 2*3^n-2. The exact values for one to three bars are 3, 10, 28, and four bars can need 70. | (M bound) Find the growth rate for four places. It lies between 2 and 3. Divide each bar into the halves {0,1} and {2,3} and bound how often a shortest play comes back to one choice of halves. |
~~~

Changes in `research/bars/long_plays.md`:

* First paragraph: replace "and for $n\\le4$ no machine needs more" by "and [no machine needs more](longest_plays.md)", and drop the last sentence with $C\\cdot2.31^n$.
* After Theorem 4 add: "A sharper bound, $2(k-1)^n-2$, is in [the longest play](longest_plays.md). It is exact for three places."
* Replace "We conjecture $D_3(n)=2(2^n-1)$ for every $n$." by "In fact $D_3(n)=2(2^n-1)$ for every $n$, by [the longest play](longest_plays.md)."
* Limits: replace the two sentences on the limit of $D_3(n)^{1/n}$ by "The limit of $D_3(n)^{1/n}$ is 2."
* The entry on Wojciechowski can stay.

## (g) index/dead_ends.md

~~~
### halves_once
- tried: Bound plays with four places per bar by (n+1)2^n by showing that a shortest play meets each choice of halves, {0,1} or {2,3} for every bar, in one straight piece.
- why: A longest play of three bars can come back to a choice of halves. Of the 80 plays with 28 moves found from starts up to symmetry, 36 do so.
- where: research/bars/longest_plays.md
- instead: long_play_bound, which divides each bar by its gaps and remembers the gap crossed last.
- for: cost bound
~~~

# Filing rows for outside supply

## index/theorems.md

### coin_price
- status: lean
- where: research/motion/outside_supply.md; proofs/OutsideSupply.lean `price` `price_lifted` `coins_exact` `endless_is` `round_is` `swallowed_exactly`
- says: In any mechanism of sliding and falling parts that shows only moves of the puzzle, each play uses at least as many falls as it shows one-way moves, also if the hand lifts fallen parts again. A coin box whose shaft has h>=1 ledges attains this for every puzzle: j one-way moves use exactly j/(h+1) coins from the hand, rounded up, and reversible moves are free. Coins without end, or one coin that the hand lifts back, play every puzzle with all move counts kept, which is exactly the class of one latch.
- limits: The shaft, coin and solids are places with rules, without shapes. In the coin box the coin moves no solid while it falls, and it never climbs by itself. What shows only during a fall is not seen.
- for: M cost limit
- needs: OneLatch

### outside_bins
- status: lean
- where: research/motion/outside_supply.md; proofs/OutsideSupply.lean `cards_exactly` `fair_cards_exactly` `bin_not_small` `bounded_bins` `bounded_needs` `debt_small`
- says: A box with finitely many inner positions and d bins of equal pieces has its moves on a finite deck of cards exactly when spare pieces never get in the way and each move shifts a bounded number of pieces. One bin without a limit and a wheel of three colors play like no finite mechanism, although every step can be reversed. Bins for at most c pieces give (c+1)^d arrangements per inner position, all needed in the wheel example. If counts may go below zero the inside alone plays the same.
- limits: The player sees only the inside. Single hand moves between cards are not modelled and no question of solving is treated.
- for: M limit
- needs: vector_addition dickson_lemma

### shelf_parts
- status: lean
- where: research/motion/outside_supply.md; proofs/OutsideSupply.lean `shelf_adds_nothing` `equal_parts`
- says: A box whose n parts may also lie on a shelf outside plays like the closed box where each part has one more place, with (a+1)^n arrangements for a places. Equal parts can be exchanged and no play notices it.
- limits: The box feels only which parts are inside and where. The set of parts is finite.
- for: M

## index/lean.csv

OutsideSupply,price price_lifted coins_exact endless_is round_is swallowed_exactly cards_exactly fair_cards_exactly bin_not_small bounded_bins bounded_needs debt_small shelf_adds_nothing equal_parts,"A visible one-way move costs at least one fall and a coin with h ledges pays for exactly h+1 of them; swallowed coins without end or one returning coin are worth one latch; bins of equal pieces are exactly finite decks of cards when spare pieces never hurt and moves are bounded; one unlimited bin is more than any finite mechanism; a shelf adds nothing",Motion,M cost limit

## index/known.md

### vector_addition
- cite: Karp and Miller, Parallel program schemata, 1969; Hopcroft and Pansiot, On the reachability problem for 5-dimensional vector addition systems, 1979; overview https://en.wikipedia.org/wiki/Vector_addition_system
- says: A vector addition system has counters that never go below zero and finitely many vectors that may be added. With a finite graph of states it is a vector addition system with states. Both are closely related to Petri nets.
- read: overview only
- gives: The standard name for a finite box with bins of equal pieces.
- use: Look here for results on puzzles with an unlimited number of equal pieces.
- for: M limit
- where: research/motion/outside_supply.md

### dickson_lemma
- cite: Dickson's lemma, https://en.wikipedia.org/wiki/Dickson%27s_lemma
- says: Every set of vectors of natural numbers has only finitely many minimal members.
- read: statement
- gives: If more pieces never hurt, finitely many least stocks decide whether a move is possible. Proved in Lean as `OutsideSupply.least_stocks`.
- use: Turn a rule that is monotone in the number of pieces into a finite list.
- for: M
- where: research/motion/outside_supply.md

## index/dead_ends.md

### one_coin_per_move
- tried: Show that every one-way move needs its own swallowed coin.
- why: A coin that rests on a ledge falls twice, in and out, and both falls can show a one-way move.
- where: research/motion/outside_supply.md; proofs/OutsideSupply.lean `coins_exact`
- instead: coin_price, which counts falls.
- for: cost

### coin_without_ledge
- tried: Let a coin fall straight through the box to make a one-way move.
- why: If the coin strikes nothing on its way, the inside is the same before and after, so what the box shows can't change.
- where: research/motion/outside_supply.md
- instead: coin_price with at least one ledge, or a flap that the coin strikes as it falls. The flap pays for one move for each coin.
- for: M

## research/open_questions.md

| [The smallest coin box](motion/outside_supply.md) | A coin shaft with h ledges pays for exactly h + 1 one-way moves with each coin (`coin_price`). Its solids are only places with rules so far. | (M) Draw the box for three positions in a one-way circle with one ledge as loose blocks, and count the parts. |

## index/plain_words.md

- coin, coins, token, supply, refill, budget, pile: coin_price outside_bins shelf_parts
- add to "one-way": coin_price
- add to "escape, free, remove": shelf_parts
- bin, count, counter, chips, pegs, equal: outside_bins vector_addition

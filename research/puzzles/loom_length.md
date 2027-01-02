# How long can the way out of a Loom card get?

[Loom](../../lab/loom/) is a card with a maze of lanes in it. Floats stand in the maze. The card only moves along, each float only moves across, and a push moves one part. The card is out when it has passed under all floats.

**In short.** For a fixed number k of floats the way out of a maze with R rows can take a number of pushes of order R^k, and never more than that order. One more float multiplies the length. This needs only one mouth and floats two columns apart, so it holds for the printed form. But a card that is as long as possible offers no choice at all: it is one long zigzag. Length and choice compete for the same lanes, so a good card is far from the longest one.

Each statement below is marked **known**, **proof** (on paper, not in Lean) or **experiment** (found by a program).

## What is known about climbers

Two climbers stand at the two feet of a mountain range and want to meet on the top, always at equal height.

- **Known.** If the range has finitely many peaks and valleys and never drops below its feet, they can. The same holds for any number of climbers on ranges of their own. [Synchronized tracks](../travel/height_bounds.md) has the proof by counting odd corners.
- **Known.** For a range with n corners the two climbers need at most n²/4 stages, and some ranges need n²/4 − O(n). Both halves are in appendix A of Dyer, Jerrum and Müller, [On the switch Markov chain for perfect matchings](https://arxiv.org/abs/1501.07725) (2015). Their long ranges leave the climbers only one way.
- **Known.** Goodman, Pach and Yap, [Mountain climbing, ladder moving, and the ring-width of a polygon](https://doi.org/10.2307/2323971) (1989), gave the upper bound of order n². The paper above says so and adds that it found no exact worst case in print. The quadratic lower bound is also credited to Buchin, Buchin, Knauer, Rote and Wenk, *How difficult is it to walk the dog?* (2007). These two texts were not open to read, so this line rests on those who cite them.
- For more than two climbers no count of stages turned up in print. [Synchronized tracks](../travel/height_bounds.md#an-exact-family-with-nested-turns) has one: nested turns with m₁, …, m_k slopes force the product m₁···m_k.

## The model, and where it differs

The card has R rows and L columns of cells with walls between some of them. At stop c float i stands over column c − 1 − ρ_i, where ρ_i is the distance of its rod from the first one. The card goes from a stop to the next if every float has an open way there in its row. A float changes its row if there is no wall in between. Beside the card a float stays where it is. A push moves one part any distance and ends on a stop. [rules.js](../../lab/loom/rules.js) has the exact rule.

A **lane** of a float is a longest run of stops through which the card can be pushed while the float stays in its row. A **fold** is a place where a float can change from one lane to another.

| Climbers | Loom |
| --- | --- |
| common height | stop of the card |
| place of a climber on the range | place of a float in its corridor |
| slope | lane |
| peak or valley | fold |
| a stage: all walk up, or all walk down | one push of the card |
| passing a peak costs nothing | changing lanes is a push of its own |

So the floats are coupled only through the card, just as the climbers are coupled only through their height. Three things are new. A maze may fork and have rooms. All floats run through the same card, one rod behind the other. A latch that drops in behind the card takes away the stops before it, and then a way out is no longer certain.

**Proof: without folds it is weaker than the climbers.** Suppose each float has a channel between one upper and one lower wall, with a single opening in every column. Then at each stop a float can reach every row it could ever need there. So the card never has to go back. Push it until it stops, move the floats that are in the way, push again. That takes at most k + 1 pushes per stop, and no wall shape can make it longer. Only corridors that turn back on themselves give the climbers' theorem and its long ways.

## The limit

Take one lane for each float. If the lanes have a stop in common, call them a **set of lanes**. Every position belongs to exactly one set, and the card can be pushed between any two positions of the same set.

**Proof: if V sets of lanes can be reached, a shortest way out has at most 2V − 1 pushes.** Look at the positions after each push. A push of the card stays in its set. A push of a float changes the set. If a shortest way out came back to a set, one push of the card could replace everything in between, and that was at least two pushes of floats. So each set is visited once. That leaves at most V − 1 pushes of floats and at most one push of the card in each set. ∎

With N_i lanes for float i, V is at most N₁···N_k. This is the cell argument of [Synchronized tracks](../travel/height_bounds.md#two-counting-tools), now for mazes with forks and rooms and for the count in pushes.

## Long cards

[long_fish.js](../../lab/loom/long_fish.js) builds both families.

**Proof: floats in bands of their own, `nested`.** Float i runs in a serpentine of m_i lanes, m_i odd, in rows of its own. Its folds lie at stops i and 2k − 1 − i, for i = 0, …, k − 1. So the folds of each float lie inside those of the float before it, and all 2k fold stops differ.

- Float i can reach its far fold only while all later floats are in their last lanes, and its near fold only while all later floats are in their first lanes.
- So float i goes one lane on, then all later floats have to run through everything they have, and float i can go one lane on again. In every set but the first and the last, exactly two pushes of floats are possible, one on and one back.
- The sets form a single line through all m₁···m_k of them, as in a counter whose digits run up and down in turn.
- Neighbouring folds on this line are at different stops, so each set needs its push of the card. The fewest pushes are **2·m₁···m_k − 1**. ∎

The card has m₁ + … + m_k rows and 2k columns if the rods are at most one column apart, 3k − 1 columns if they are two apart.

**Proof: one mouth and one corridor for all floats, `stairs`.** All floats start in front of the same mouth, with rods g ≥ 1 columns apart. The corridor uses every row once. It is k serpentines one below the other, each with m lanes, m odd. Call the last one T_0, the one before it T_1, and so on, so the corridor starts with T_(k−1). In T_j the near folds are in column j(1 − g) and the far folds in column 2k − 1 − j(1 + g), up to a common shift.

A way out exists. One corridor is one mountain range for each float, and the climbers' theorem holds for any number of ranges.

- Let float i stand at a near fold of T_i. Then float i + 1 is one column short of the near folds of T_(i+1). No lane inside or behind T_(i+1) reaches that far back. So float i + 1 is still before T_(i+1).
- Let float i stand at a far fold of T_i. Then float i + 1 is one column beyond the far folds of T_(i+1). No lane before or inside T_(i+1) reaches that far. So float i + 1 is already behind T_(i+1).
- Float i passes m − 1 folds on its way through T_i, far and near in turn. Between two of them float i + 1 has to go through all of T_(i+1). So one trip of float i forces at least m − 2 trips of float i + 1.
- Float 0 makes at least one trip. So the last float makes at least (m − 2)^(k−1) trips with m − 1 pushes each, and between two pushes of one float the card has to move.

The fewest pushes are **more than 2(m − 1)(m − 2)^(k−1)**. ∎ The card has k(m − 1) + 1 rows and 2k + (k − 1)(g − 1) columns. Several such stairs side by side, down and up in turn, multiply the length, because the same argument holds in each of them.

**Experiment.** The solver finds the exact number for 40 cards of the first family, and more than the proved number for 13 cards of the second. None of 400 random mazes needs more than the limit. A card with folds that are not one inside the other falls from 17 pushes to 7.

| Card | Floats | Rows × columns | Fewest pushes | Proved |
| --- | --- | --- | --- | --- |
| `nested([3,3,3], 2)` | 3 | 9 × 8 | 53 | exactly 53 |
| `nested([5,5,5], 2)` | 3 | 15 × 8 | 249 | exactly 249 |
| `stairs(3, 3, 2)` | 3 | 7 × 8 | 93 | more than 4 |
| `stairs(3, 5, 2)` | 3 | 13 × 8 | 361 | more than 72 |
| `stairs(3, 7, 2)` | 3 | 19 × 8 | 901 | more than 300 |

## How it grows

**Proof.** In a shortest way out at most k pushes of floats lie between two pushes of the card, one for each float. Each push of the card has a set of its own with at least two stops. Each of the L + ρ + 2 stops belongs to at most R^k sets, where ρ is the largest distance between two rods. So there are at most (L + ρ + 2)·R^k/2 pushes of the card and

fewest pushes ≤ (k + 1)(L + ρ + 2)·R^k/2.

Stairs side by side reach this order. So for a fixed number of floats and fixed rods the longest way out is of order **columns × rows^k**, with one mouth or with many. ∎

One more float multiplies the length by the number of rows. One more column only adds to it.

## Long or interesting, not both

**Proof: a card that reaches the limit has no choice.** With 2V − 1 pushes the way out visits all V sets, each once. Suppose a float could be pushed from one of them into another that is neither the one before nor the one after. That shortcut costs at most three pushes, card, float, card. The way out needs at least five between the two. So there is no such push. The sets form a line, a player can only go on or back, and every position is at most one push away from the solution. ∎

**Proof: the price of choice.** A way out that leaves out W of the V sets has at most 2(V − W) − 1 pushes. Every position in a visited set is at most one push from the solution. So only the sets that are left out can lead a player further astray, and each of them costs two pushes of the greatest length.

This is why both families score worst in play: no wrong push ever leads three pushes astray, so the whole way out is one dull run. They show what is possible and what to avoid.

## Open

- Fish of a wished length in the printed form, 5 rows and 10 columns with the floats two columns apart. Six searches of 40,000 steps found 61 or 62 pushes each (experiment), far more than a player wants. Next step: search for length and choice together and compare with the present generator.
- The true greatest length of that form. The limit above is far from it.

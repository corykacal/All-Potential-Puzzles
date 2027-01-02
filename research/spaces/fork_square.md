# Two readings of one choice

Make three left tiles with two marks each. Use marked or blank for each position. On the right there is one tile with both marks. Before anyone names a position, pick one left tile. The two tiles must match at whichever position is checked. Compare these two trays.

| Left tiles | First mark can match | Second mark can match | One tile passes both | Minimum travel limits in the construction |
|---|---|---|---|---:|
| 01, 10, 11 | Yes | Yes | Yes | 2 |
| 01, 10, 00 | Yes | Yes | No | 3 |

The elementary tile test has a second use. It exposes the difference between choosing a physical solution and combining mathematical symbols for solutions. Even recording signed words **in order**, before imposing commutativity, can lose the distinction. The budget counts refer to the full puzzle below.

## The thirteen settings

Take the [origin and marker game](axis_gap.md#a-game-with-at-most-four-outcomes-per-setting). Keep all private outcomes and erasure maps. Replace just $T$ by two incomparable copies $T_0,T_1$ with the same old inputs. A marker still names the family $T$. Add the following outcomes.

* At the left middle $\ell T$ add three tiles from one row of the table. At the right middle $rT$ add one tile, 11.
* At each $T_i$ add two symbols, 0 and 1. The new tiles at either middle go to their digit at position $i$, counting from zero. No earlier arrow lands on a new tile.

This defines a commuting diagram of discrete solution sets. It demands one choice with two possible future readings. The cost is the number of [independent bounds](bare_diagrams.md#what-the-puzzle-must-reproduce) on the same ideal mechanism throughout its thirteen settings.

**Lower bound.** Restrict temporarily to one copy of $T$. The private corner images at each common top still exclude comparison of different corners. A middle retains a private origin that the foreign corner lacks and misses the private origin of that corner. The original marker erasures still exclude the other comparisons in the [two-axis proof](axis_gap.md#why-every-two-axis-attempt-fails). Two axes therefore force some corner below *both* middles of its opposite top. This is impossible at $D$ and $E$, where the two images are disjoint. At $T$, a single outcome from $x$ must go to a fixed left and a fixed right outcome whose readings agree in both copies. Private outcomes cannot do this. The second row has no matching tile. One axis is excluded in either game by the corner images.

**Upper bound.** With a matching tile use the [plane](axis_gap.md#why-two-limits-suffice-with-compatible-reference-solutions). Send all extra comparisons to the matching tile at the middles and its digit at the tops. These constants commute. Three axes always work by the original exact order. In both layouts multiply integer ranks by four and increment the first coordinate of $T_0$ and the second of $T_1$ by one. Neither dominates the other. No other comparison changes since the old top was maximal. The [priced gate compiler](filtration.md) now realizes the diagrams on all affordable timed plays at the prescribed settings.

## Even reduced words can agree

At each stage form the free group with one generator per outcome. Maps send generators to their prescribed images. Remember the augmentation sending each generator to $1$ in the additive group of integers. This is a test of the outcome diagram, not the fundamental group of the original discrete space.

Here is a natural isomorphism from the first game to the second. Fix all shared generators. At the left middle send the disappearing generator to

$$
11\longmapsto 10\, (00)^{-1}\,01.
$$

Reading the first digit gives $1\,0^{-1}\,0$, which reduces to $1$. The second gives $0\,0^{-1}\,1$, also reducing to $1$. Every incoming map lands on private outcomes that stayed fixed. The inverse sends $00$ to $01\,(11)^{-1}\,10$. Substituting either way cancels inverse neighbors and recovers the original word. Both transformations preserve the augmentation.

Abelianizing gives an integral change of basis sending $e_{11}$ to $e_{10}-e_{00}+e_{01}$. Thus the games have isomorphic augmented integral homology diagrams, also after passing to any field. All higher homology vanishes. Demanding a nonnegative integral vector with coefficient sum one would recover an actual choice. The minus sign is exactly what lets the substitution pass both tests. The same calculation works with the left three corners of any binary rectangle by flipping either digit throughout.

This yields a practical restriction on a universal model. Replacing component sets by their abstract free groups and maps, even with augmentation, cannot in general preserve minimum travel limits. Recording the distinguished positive generators would retain the discarded information.

## Checks and comparisons

The [generator](../../lab/fork_square.py) uses 45 handles in both cases. Choose the missing tile and the request independently. The [checker](../../lab/test_fork_square.py) compares the actual joint images for all 16 choices, validates the commuting maps, and checks both word substitutions on every generator of all 35 prescribed arrows including identities.

~~~console
python -B lab/fork_square.py
python -B lab/fork_square.py --missing 11 --show model
python -B lab/test_fork_square.py
~~~

[Alonso and Kerber](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2023.7) study linearization of persistent sets. See [the comparison with prior work](fork_prior.md) for the role of maps induced by spaces. The [permutation construction](fork_twins.md) gives a different restriction in which every extra reading is bijective. Here the two readings merge labels. The tile and word arguments are mathematical, with finite checks. The application of the fork obstruction uses its proof with extra outcomes. This extension is outside the Lean statement for the original game. Hardware and priority remain unverified.

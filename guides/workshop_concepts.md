# Toggles · six moves across

**Turn all three pegs in the top row outward and all three in the bottom row inward.** Can you do it in six turns under each rule? Try one order on all three sheets.

## Set up after a spill

You only need the tray and six identical tiles. Put the three notches near you and the single notch at the far edge. Fill the pockets with all six pegs toward you.

## Play

1. Choose one rule below.
2. Lift **one** tile, turn it end for end and put it back in the same pocket.
3. Look at the pegs. A peg facing the other row points **inward** and counts as **on**. Undo the turn if it breaks your rule.
4. Win in six turns with all six pegs pointing away from you.

| Rule | What to look for after each turn |
| --- | --- |
| Open | At least one peg points inward. |
| Shell | At least one points inward and at least one points outward. |
| Restricted | At least one points inward. If both rows have inward pegs, each row has exactly one. |

<details>
<summary>Optional checker bars</summary>

Sort the four bars by their large holes. **ANY** has paired holes on each side of the middle lane. **ZERO** has five holes in a straight line. The two identical **ONE** bars each have a single hole offset from the other four.

Lower a bar over both locating posts, label up. Its middle lane can sit over any of the three tiles. Rotate the bar half a turn to use the opposite row. Try the checks below without forcing a peg.

| Rule | How to check with the bars |
| --- | --- |
| Open | Seat ANY over either row, with its middle lane over an inward peg. |
| Shell | Point to an outward peg, then seat ANY over an inward peg. |
| Restricted | Seat ANY and ZERO on opposite rows, or seat ONE on each row. |

The bars should sit flat. Take them off before turning a tile. Only tile turns count.

</details>

## Why the same goal feels different

The [six-toggle model](../research/spaces/face_census.md) preserves shortest distances between states shared by the three rules. The number of shortest routes changes sharply. The bars adapt the idea of [choosing a true condition](../research/universal/triangle_selector.md) to a removable [registered fit check](../research/puzzles/comb_fit.md). The [Exchange proof](../proofs/Exchange.lean) covers the discrete counts. Restricted uses the Bridge rule in that proof. Here the player checks the outward peg in Shell by sight. The [clamped Exchange mechanism](../research/puzzles/exchange.md) is a separate research design.

<details>
<summary>Solution counts and validation</summary>

Every tile must turn at least once. Of the 720 orders that turn each tile once, 36 switch off the entire top row before any bottom peg turns on. Those leave the board empty. The other **684** work in Open.

Shell excludes a further 36 orders that activate the entire bottom row before deactivating a top peg. It leaves **648** shortest orders and 62 legal settings.

Restricted permits a mixed position only with one peg on in each row. A six-turn solution must switch off two top pegs, turn on one bottom peg, switch off the last top peg, then turn on the last two bottom pegs. Each row can be ordered six ways, giving **36** solutions.

### Try a different pair

In [Toggles](https://corykacal.github.io/All-Potential-Puzzles/#%7B%22version%22%3A1%2C%22family%22%3A%22toggles%22%2C%22level%22%3A1%2C%22size%22%3A1%2C%22seed%22%3A42%2C%22params%22%3A%7B%7D%7D), choose **Restricted → How to solve → Try all 9 peg pairs**. Pick a pair to see the board after turn three, or pick a turn order and press **Play from start**. Look for the same two inward pegs on your tray.

For example, choose **A1 + B2**. Turn A2 and A3 outward in either order, then B2 inward. Only A1 and B2 point inward. Turn A1 outward, then B1 and B3 inward in either order.

The [adjacent swap theorem](../research/spaces/face_swaps.md) explains why this gives nine strategies. Swapping neighboring turns while keeping every position legal lets you rearrange the first two turns and the last two. Each pair has four orders. Changing the pair requires a different strategy. The [replay test](../test_toggles.js) groups all shortest orders independently by legal swaps and compares each group with the four animated paths. Open and Shell each have one connected group.

An independent enumeration of the hole patterns at all three offsets found 63 legal settings in Open and 23 in Restricted. Searching from all 23 common settings gave equal distances for all 529 ordered pairs. Checking all 720 orders reproduced all three counts in the [Workshop tests](../test_toggles.js).

</details>

<details>
<summary>For contributors · two shared additive readings suffice</summary>

The [mixed trade criterion](../research/spaces/row_trades.md#a-mixed-trade-criterion) applies to downward closed families that include the empty set. Check “at least one inward peg” separately. For the remaining conditions, add the weights of the inward pegs in each line below. Both sums must stay at or below the chosen caps.

| Weights in order A1 A2 A3 B1 B2 B3 | Open | Shell | Restricted |
| --- | ---: | ---: | ---: |
| 2 2 2 1 1 4 | 12 | 11 | 6 |
| 2 2 2 3 3 0 | 12 | 12 | 6 |

Each sum reaches 12 with all pegs inward. The first line has positive weights everywhere, so Shell excludes just that position. In Restricted, a full single row scores 6 on each line. A pair with one peg in each row also fits. Every mixed triple scores 12 across the two lines combined, with a first sum of 4, 5, 7 or 8. One sum must exceed 6. Every larger set contains a mixed triple.

One additive reading cannot work. Restricted rejects the triples A1 A2 B1 and A3 B2 B3, yet accepts the two full single rows. Both pairs of triples use every peg exactly once, so their combined weights agree. Rejecting both mixed triples would put their total above twice the cap, while accepting both full rows puts the same total at or below twice the cap.

The [reading test](../test_toggle_readings.js) compares the visual rule, both sums and the solver over all 64 positions and checks all 720 turn orders per rule. The [gauge test](../test_toggles.js) also checks the actual openings against the visual rule. Players can use their eyes alone. The two-reading minimum concerns additive tests with fixed weights and adjustable caps.

</details>

## Prototype checks

At the proposed 22 mm pitch the square tray is 88 mm across. Tile centers are 22 mm apart along a row and 37.4 mm apart between rows. Each square peg is 7.04 mm wide and sits 7.04 mm from its tile center. The five lanes of a 118.8 mm bar allow its middle hole to select the left, middle or right tile. The post holes sit off the centerline to distinguish inward from outward.

The checker tests the position at the end of a turn. A continuous mechanical interlock would need additional guides. The count assumes each bar is registered on both posts and no peg or bar flexes past a blocked hole.

Mix the single-color tray and tiles and try the setup again without the screen. If printing optional gauges, test one row and a ONE bar first. It must seat over a single inward peg in each lane and stay visibly raised over two inward pegs. Turn the bar around and check that incorrect registration cannot pass. Physical fit, handling and impact resistance remain untested.

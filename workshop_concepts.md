# Toggles · six moves across

**Turn all three pegs in the top row outward and all three in the bottom row inward.** Can you do it in six turns under each rule? Try one order on all three sheets.

## Set up after a spill

Turn the tray so the single notch is farthest from you and the three notches are nearest. The six tiles are interchangeable. Start with all six pegs toward you. A peg pointing toward the opposite row is on. Finish with all six pegs pointing away from you.

Sort the four checker bars by their large holes. **ANY** has paired holes on each side of the middle lane. **ZERO** has five holes in a straight line. The two identical **ONE** bars each have a single hole offset from the other four. The smaller holes are for the locating posts.

## Play

Remove the bars. Lift **one** tile by its peg, turn it end for end and return it to the same pocket, peg up. Lower each required bar over both locating posts. Its middle lane can sit over any of the three tiles. Rotate the bar half a turn to use the opposite row. If the bars cannot sit flat, undo the turn. Never force a peg.

| Challenge | Which bars must sit flat after each turn? |
| --- | --- |
| Open | Seat ANY over either row, with its middle lane over an inward peg. |
| Shell | Point to an outward peg, then seat ANY over an inward peg. You must have at least one peg pointing each way. |
| Restricted | Seat ANY and ZERO on opposite rows, or seat ONE on each row. |

Only the tile turns count. Moving a bar selects a way to check a position. The bars come off between turns, so players must observe the one-tile rule.

## Why the same goal feels different

The [six-toggle model](research/face_census.md) preserves shortest distances between states shared by the three rules. The number of shortest routes changes sharply. The bars adapt the idea of [choosing a true condition](research/triangle_selector.md) to a removable [registered fit check](research/comb_fit.md). The [Exchange proof](proofs/Exchange.lean) covers the discrete counts. Restricted uses the Bridge rule in that proof. Here the player checks the outward peg in Shell by sight. The [clamped Exchange mechanism](research/exchange.md) is a separate research design.

<details>
<summary>Solution counts and validation</summary>

Every tile must turn at least once. Of the 720 orders that turn each tile once, 36 switch off the entire top row before any bottom peg turns on. Those leave the board empty. The other **684** work in Open.

Shell excludes a further 36 orders that activate the entire bottom row before deactivating a top peg. It leaves **648** shortest orders and 62 legal settings.

Restricted permits a mixed position only with one peg on in each row. A six-turn solution must switch off two top pegs, turn on one bottom peg, switch off the last top peg, then turn on the last two bottom pegs. Each row can be ordered six ways, giving **36** solutions.

### Try a different pair

In [Toggles](https://corykacal.github.io/All-Potential-Puzzles/#toggles), choose **Restricted → How to solve → Try all 9 peg pairs**. Pick a pair to see the board after turn three, or pick a turn order and press **Play from start**. Use the same six tiles and both ONE bars to check the position on your tray.

For example, choose **A1 + B2**. Turn A2 and A3 outward in either order, then B2 inward. Only A1 and B2 point inward. Turn A1 outward, then B1 and B3 inward in either order.

The [adjacent swap theorem](research/face_swaps.md) explains why this gives nine strategies. Swapping neighboring turns while keeping every position legal lets you rearrange the first two turns and the last two. Each pair has four orders. Changing the pair requires a different strategy. The [replay test](test_toggles.js) groups all shortest orders independently by legal swaps and compares each group with the four animated paths. Open and Shell each have one connected group.

An independent enumeration of the hole patterns at all three offsets found 63 legal settings in Open and 23 in Restricted. Searching from all 23 common settings gave equal distances for all 529 ordered pairs. Checking all 720 orders reproduced all three counts in the [Workshop tests](test_toggles.js).

</details>

## Prototype checks

At the proposed 22 mm pitch the square tray is 88 mm across. Tile centers are 22 mm apart along a row and 37.4 mm apart between rows. Each square peg is 7.04 mm wide and sits 7.04 mm from its tile center. The five lanes of a 118.8 mm bar allow its middle hole to select the left, middle or right tile. The post holes sit off the centerline to distinguish inward from outward.

The checker tests the position at the end of a turn. A continuous mechanical interlock would need additional guides. The count assumes each bar is registered on both posts and no peg or bar flexes past a blocked hole.

Before printing a full set, test one row and a ONE bar. It must seat over a single inward peg in each lane and stay visibly raised over two inward pegs. Turn the bar around and check that incorrect registration cannot pass. Then mix the complete single-color set and try the setup again without the screen. Physical fit, handling and impact resistance remain untested.

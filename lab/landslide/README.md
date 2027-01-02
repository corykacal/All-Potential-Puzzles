# Landslide

A shallow box under a clear lid. Eight bars cross each other on the floor, four slide left and right, four slide to and fro. Tip one side down and every bar that can move slides at once, and so does the star coin. Get the coin out of the low slot into the open cup with the same star.

## Unfinished

Decided: 7 by 7 cells, bars 4, 3, 2, 2 in both directions. The search over all ways to fill the lanes is complete, its numbers stand under Supply. Next, in this order:

1. Look for boxes that come home when one corner is held down and shaken. That is easier to do than two rounds of side tips, and [the corner theorem](../../research/puzzles/landslide_reset.md) says when it works.
2. Store the boxes, one list per level, and an easy list for level 1.
3. One `rules.js` with the engine, the shakers, the limits and `make(level, seed)`, checked by `test_rules.js`.
4. Draw the two pictures again from the new level 3 and adjust the texts in `landslide.js`.

The 108 ways to fill the lanes that passed, numbered as in `search.js`, which finds their starts again in seconds:
659961 905908 907966 1211510 1297732 1299353 1371272 1575150 1575151 1606005 1608063 1614237 1654785 2415218 2415443 2415455 2416054 2454432 2454433 2455020 2532531 2532533 2534269 2538790 2563866 2565924 2571720 2572039 2615066 2625126 2625127 2625366 2625606 2631638 2631640 2637547 2645723 2645778 2645780 2645936 2645965 2646186 2646232 2646544 2668344 2668345 2668360 2668584 2668824 2670402 2670403 2670418 2670642 2670882 2677056 2720024 2720632 2742432 2742433 2742447 2742672 2743032 2766340 2822732 2915403 2916012 2945470 2947528 2995145 3019866 3019867 3020364 3119526 3162494 3162772 3163102 3204694 3269806 3288032 3288141 3310440 3310441 3362120 3409323 3409324 3409344 3409345 3409348 3409563 3503992 3556979 3656892 3878464 3878688 3878928 3977270 4072426 4090652 4090761 4113060 4113061 4145996 4146004 4146221 4146228 4146233 4146832 4179146

## What is known

**Side tips.** A tip moves the bars of one direction. Lanes do not touch each other and the other bars stand still, so the result does not depend on which bar moves first. A tip over a corner has no such guarantee.

**Reset without a card.** Take the coin out of the cup and keep it in the hand. Tip left, back, right, front, one side at a time until everything stops, and go round twice. In the boxes that are accepted this brings all bars to one place from every legal laying, also from bars left half-way. Then drop the coin into the slot and tip left, back, and a few sides more. That is the start. The check is complete, not sampled: after left and back everything lies on whole cells at rest, so it is enough to push all such layings through the other six tips and demand that one is left.

- Set of bars 3, 2, 2, 2 in both directions on 6 by 6 cells: 152,100 ways to fill the lanes, 988 have this reset and a start that is never lost by side tips, 207 of them have no dead end from any handling.
- The reset fails when the coin stays in the box. None of 40 candidates passed the complete check, although random trials had suggested it.

**No dead end.** A position counts as reachable when single steps of single pieces lead to it, which covers every shake, half tip and corner. A box is accepted when side tips can free the coin from all of them.

**Blind shaking.** `share` in `engine.js` plays 16 shakers: any side, back and forth, round in both directions, and towards each of the four corners, each with full strokes and with strokes that end early. The measure is the share of 1,000 shakes that have the coin out within 150 strokes, about 50 seconds. A box for levels 2 to 4 may have at most 5 % with every one of them. This box must be refused, a tenth were out within 153 strokes:

    ...AAA
    .BBC..
    ...C..
    ..DEEF
    .GD..F
    .GHHoF>

**Supply.** All 4,235,364 ways to fill the lanes of the large floor were searched with the reset of two rounds. 3,151,288 can be laid at all. In 1,534,186 the coin stays in after left and back and side tips never lose the start, and 76,025 of these have a position at least six tips from the exit. 22,777 come home from every laying, 5,125 of them have no dead end from any handling. 108 have a start that takes at least six tips and about twelve or more with guessing, and that no shaker opens in more than 8 % of 150 strokes. They give 774 starts with endings of up to six tips.

## Only a print can show

How steep a tip must be, whether bars wedge where they cross, whether a full stop is easy to feel, and whether people find the same boxes hard as the simulated person does.

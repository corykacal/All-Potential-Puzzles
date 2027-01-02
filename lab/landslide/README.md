# Landslide

A shallow box under a clear lid. Eight bars cross each other on the floor, four slide left and right, four slide to and fro. Tip one side down and every bar that can move slides at once, and so does the star coin. Get the coin out of the low slot into the open cup with the same star.

## Next step

Unfinished. In this order:

1. Move the engine, the shakers and the limits of `engine.js` into `rules.js`, with `test_rules.js` as the check.
2. Fix the floor (6 or 7 cells), the set of bars and the ending of the reset. Run `search.js` over the whole set in parts and store the boxes that pass, one list per level. `make(level, seed)` then picks from the list.
3. Draw the two pictures again from the new level 3 and adjust the texts in `landslide.js`.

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

**Supply.** 4, 3, 2, 2 in both directions on 7 by 7 cells gives about 20 times as many good boxes as the small floor: a sample of 330,000 from 4.2 million ways to fill the lanes had 387 with the reset and no dead end.

## Only a print can show

How steep a tip must be, whether bars wedge where they cross, whether a full stop is easy to feel, and whether people find the same boxes hard as the simulated person does.

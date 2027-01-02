# Second reading of one bar and a punched card

This is a second reading of [One bar and a punched card](punched_card.md). The theorem there holds as long as the bar stays level and does not turn. This note names two limits that belong with it and gives a version in unit cubes. A program confirmed the cube version on small trays. It has no Lean proof yet.

## What the reading found

- **The written proof is right for a level bar.** A bar at a height between its two stops gives no extra freedom, because a toe that is partly in the upper layer still meets the ledge.
- **The bar has to stay level.** If one end could drop alone, it would free its slider while a slider at the far end is in a wrong place. This needs no gaps. A real tray has to guide the bar so that both ends move together.
- **The card switches moves, not positions.** Every position of the sliders can be set up by hand with every card. Only the moves between positions change. The key of [the box for all puzzles](two_keys.md) is different, since it also decides which positions are possible.
- **The push length matters.** With pushes of one cell a single loose part is not enough for every puzzle (`index/theorems.md`, `one_key`). Here one push is longer than the toe, so the toe can hold a slider that is half way.

## The tray in unit cubes

Axis x runs along the tray, the sliders move along y, and z is up. There are n sliders. Slider i has the places 0 to mᵢ − 1, M is the largest mᵢ, and one push is two cells long. A rule names a slider `who`, its lower place `low` and the places it allows for every other slider. There are E rules. Rule j has its dock at x = 3j. Put R = 3E + 1, rowᵢ = 4Mi + 2M and top = 4Mn. The cells below are for every part at its home place.

**Pocket.** For rule j, slider i and a number d: if i is `who`, then 2·low ≤ d ≤ 2·low + 2. Otherwise d is even and d/2 is an allowed place of slider i.

**Slider i.** Its cells have y = rowᵢ − d with −1 ≤ d ≤ 2mᵢ − 1.

- z = 0: −1 − i ≤ x ≤ R + n − i, without x = 3j and x = 3j + 1 where the pocket of rule j holds for d.
- z = 1: 0 ≤ x ≤ R and d odd, without x = 3j where i is `who` and d = 2·low + 1. The cell at 3j + 1 that stays is the ledge that stops a raised toe.

**Bar.** A beam (0, y, 2) for −1 ≤ y ≤ top, a foot (0, −1, 1) and (0, −1, 0), and for each slider a neck (0, rowᵢ, 1) with a toe (0, rowᵢ, 0) and (1, rowᵢ, 0).

**Card.** z = 0 and −1 − n ≤ x ≤ R + 1 + n. Row y = −2 is full. Row y = −1 has a hole at x = 3j for every rule that is switched on.

**Room.** In layer z = 0 each slider has a slot with its own range of x and |y − rowᵢ| ≤ 2mᵢ − 1, and the card has a slot that fits it. Above is one chamber with 0 ≤ x ≤ R, −1 ≤ y ≤ top and 1 ≤ z ≤ 3. The walls are the rest of a large block.

Every slot has a different range of x, so each slider fits only its own slot. The card is the longest part and fits only the slot of the card.

## What the arrangements look like

- The bar stands at (X, 0, h) with h = 0 or 1. Slider i is pushed by oᵢ cells with 0 ≤ oᵢ ≤ 2mᵢ − 2.
- If the bar is up, every oᵢ is even, because the toes lie between the teeth of the upper layer.
- If the bar is down, X = 3j for a rule j that is switched on, and the pocket of rule j holds for every oᵢ.
- The position read from the tray is oᵢ / 2, rounded down.
- A move along x or z moves only the bar. A move along y moves only the slider `who` of the dock where the bar is down.
- From every arrangement the bar can go back to X = 0 with every slider at a full place, and the reading stays the same on the way.

So the readings change by exactly the rules whose hole is punched. The walls are one piece. Cut between z = 0 and z = 1 they are two pieces, a base and a cover. The tray is built from below: base, sliders and card, bar, cover.

## Program check

`python -B lab/check_punched_card.py` draws 500 random trays with up to three sliders, up to three places each and up to four rules. For each tray it tries every placement of every part and every group of parts that moves one cell together. All 500 agree with their rules. It also checks that every part, the walls, the base and the cover are in one piece. This is evidence for small trays and not a proof for all sizes.

## Next step

Prove the cube version in Lean for every list of rules, with the definitions `Legal`, `Slide` and `OnePiece` of `proofs/UniversalBox.lean`. State that parts do not turn, so the bar stays level.

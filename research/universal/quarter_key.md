Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.

# A key that turns a quarter instead of a bar that drops

[One bar and a punched card](punched_card.md) plays every list of single moves while its bar stays level. A real bar leans. One end can then drop alone, and it passes a stop once about 0.4 mm of height is lost. Here a key that turns a quarter at a dock replaces the bar. All its teeth share the same turn, however the key leans. With up to 0.5 mm of free space on each side in every guide, no stop can be passed, and every stop keeps at least 0.6 mm in reserve.

The proof is on this page. [quarter_key.py](../../lab/quarter_key.py) checks its inequalities in whole numbers. Unfinished: a search with loose parts in all six directions of motion, and a proof in Lean. No print has been made.

## The parts

x runs along the tray, y across the sliders, and depth is measured down from the level axis of the shaft. All sizes are in millimetres.

**Key.** One stiff piece around a straight shaft along y.

- *Cams.* One flat plate across the shaft for each slider and one for the card, 3 thick. A cam has two blades at right angles. The wide blade reaches 7.4 from the axis and is 5.6 wide. The long blade reaches 10.8 and is 2.4 wide.
- *Arms.* Two flat arms at each end, side by side, 3.2 thick, reaching 6. One points the same way as the long blades and one the opposite way.
- *Bearings.* A round bearing of radius 3 near each end.
- *Disc.* One round disc of radius 11 and thickness 3, best in the middle of the shaft.

At turn 0 the wide blades point down and the long blades point forward along x. At a quarter turn the long blades point down and the wide blades point back.

**Rails.** The bearings run in two level slots along x. Where the arms are, the slot is only as high as an arm is thick, so the key cannot turn. At each dock these slots open. The arm that swings down finds a quarter-round recess below and ahead of the dock. The arm that swings up finds one above and behind it. The disc runs in a groove along x and keeps the shaft square to the rails.

**Sliders.** Each slider lies under its cam and moves along y. From above it shows one lane along x for every place, with a wall between neighboring lanes. The tops of the walls lie at depth 4, the floors of the lanes at 8.4, and pockets go down to 12.2. Rule e has a dock at xₑ, and the docks are 11 apart.

- A slider that rule e does not move has whole walls at dock e, and a pocket under each place in its set Sⱼ.
- The slider that rule e moves has pockets under places k and k + 1, and a crossing 3.6 wide through the wall between them.

At one end each slider has a block, 38 long, that runs in a groove along y. The other end rests on a ledge under a lip. Neighboring sliders have their blocks at opposite ends of the tray.

**Card.** A fixed strip under the last cam, at depth 8.4. It has a hole at dock e when rule e is switched on.

**A push.** Bring the key to a dock and turn it. The long blades swing down, and each one must find a pocket or a hole. If a slider stands at a wrong place, or the card is closed there, a blade meets a floor after about 51 degrees. At a quarter turn the wide blades are above the walls, and one long blade stands in line with a crossing. Push that slider by one place and turn the key back.

## What the guides allow

Let g be the free space on each side in every guide. Two placements of a rigid body differ by an affine function of the point. So what holds at both ends of a guided stretch holds in between, and the number of sliders does not matter.

1. **Height.** A bearing keeps the axis within g of its level height, at every turn. So the whole axis between the bearings stays within g.
2. **Lean.** The disc bears on its groove below the slot for the shaft, at a height q = 3 + 2g and at x = √(121 - q²) on both sides. So the sine of the angle between the shaft and its level direction, seen from above, is at most s = g / (√(121 - q²) - 0.3).
3. **Marks.** Take a point in the middle plane of a cam, p along the long blade and q along the wide one, at distance r from the axis. There is one turn θ for the whole key, so that the point lies p cos θ - q sin θ beside the axis and p sin θ + q cos θ below it. The error is at most 0.9 r (s² + d²), where d is the slope of the shaft, at most 2g over its length. That is less than 0.03.
4. **Sliders.** The block and the far end keep every point of a slider within g of its level height, up to a term of second order.

So a cam and a slider together lose at most v = 2g + 0.04 of height.

## The inequality

Call the reach of the long blade r, half its width h, the depth of the tops of the walls a, the depth of the floors b, and the width of a crossing w. Let the long blade be ψ short of straight down. Its part below the top of a wall then covers at least (r cos ψ - a - v) tan ψ + 2h along x. So it fits into a crossing only while

tan ψ ≤ (w - 2h) / (r cos ψ - a - v), up to a small term.

This is the play of the blade in the crossing divided by the length that is inside. All other long blades have the same turn, so their tips are at least r cos ψ - v below the axis. No stop is passed as long as

**r - b > 2g + r (1 - cos ψ), up to small terms.**

The left side is the height of a stop. The gap takes 2g of it. The lean of the blade in its crossing takes only r ψ² / 2, which is of second order. For a bar that drops, the loss is of first order, because one end comes down alone. With g = 0.5 the angle is at most 14.3 degrees and the inequality reads 2.4 > 1.04 + 0.34.

One more condition is needed. At every smaller turn one of the two blades must cover more than a crossing, so that the slider cannot move at all. The wide blade does this at first and the long blade takes over. Their ranges overlap.

| Gap g | Lean s | Height lost v | Wide blade holds to | Long blade holds | Height in reserve | Length in reserve | Twist needed |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0.2 | 0.020 | 0.41 | 61.6° | 26.6° to 78.4° | 1.26 | 1.6 | 23.7° |
| 0.3 | 0.030 | 0.61 | 56.8° | 28.5° to 77.6° | 1.06 | 1.4 | 21.0° |
| 0.4 | 0.040 | 0.82 | 52.0° | 30.4° to 76.8° | 0.82 | 1.1 | 18.1° |
| 0.5 | 0.050 | 1.04 | 49.8° | 32.6° to 75.7° | 0.60 | 0.8 | 14.8° |

"Height in reserve" is the largest further loss of height at every stop with which both conditions still hold. "Length in reserve" is the smallest spare length along x in step 4 of the proof. "Twist needed" is the angle between two cams of a bent or twisted shaft at which a cheat could begin. These sizes work up to a gap of 0.58.

The old bar passes a stop when 0.4 mm of height is lost. This key needs 1.6 mm, and its guides can lose only 0.4 to 1.0.

## Theorem

Take n sliders and any list of rules. A rule names a slider i, two neighboring places k and k + 1, and for every other slider j a set Sⱼ of places. There is a tray with one such key, n sliders and one card for which the following holds. Let the key and the sliders be rigid, and let them take every position and every lean that guides with a gap g of at most 0.5 allow.

1. Whatever is done, the sliders change their places one at a time, and each change is a rule with a hole in the card.
2. Each rule with a hole can be played whenever its condition holds.

So plays with k pushes match the solutions with k moves. Travel of the key is not counted.

**Sizes.** The table is for shafts up to 86 between the bearings and for 12 docks. For more docks make the blocks of the sliders longer, so that the docks times the square of 2g over the block stays the same. For a longer shaft make the disc larger in proportion. The other errors then only get smaller.

**Proof.** A slider is *between* two places when the axis of the shaft stands within 0.1 of the middle of the wall, seen from above. Otherwise it is *at* the place whose lane is under the axis. A slider cannot change its place without being between.

1. *Turn.* The turn stays between -13.7 and 97.5 degrees. At either of these two turns both arms of one end would have to stand in the rail. The two arms limit the turn in different planes, so a recess for one never frees the other.
2. *One wall.* While a slider is between, all marks of its cam lie within the thickness of the wall. So each mark deeper than a + v is in a crossing of this wall.
3. *Held.* Two crossings of one wall are at least 11 - 3.6 apart and each is 3.6 wide. If two marks are deeper than a + v and their distance along x is more than 3.6 and less than 7.4, with the small errors taken off, they cannot both be in crossings. At every turn up to the third angle in the table one of the blades has two such marks. So no slider is between.
4. *At one dock.* At every later turn the lower arm stands in a recess and has solid rail behind it, and the upper arm has solid rail ahead of it. So each end of the shaft is within X of a dock, where X = ((f + g)(sin θ + cos θ) - f + g cos θ) / sin θ and f = 1.6 is half the thickness of an arm. Both ends are at the same dock e, because the lean moves them apart by less than 11 - 2X. All cams between them are within X of xₑ.
5. *All teeth in.* At these turns the tip of every long blade is deeper than b + v. So it is in a pocket, a crossing or a hole. By step 4 this opening belongs to dock e. For the card this means that rule e has a hole. For a slider j that rule e does not move, the walls are whole at dock e. So slider j is not between, and it is at a place in Sⱼ. The slider i has a crossing at dock e only through the wall between k and k + 1.

So whenever a slider is between two places, it is the slider of a rule that is switched on, it is between the two places of this rule, and every other slider is at a place that the rule allows. This proves part 1. For part 2 keep the key level. At dock e the sweep of the long blade stays 0.7 inside a pocket, the blade has 0.6 on each side in the crossing, and the wide blade clears the walls by 1.2. ∎

With a gap of up to 0.3 the push in part 2 works from every position of the turned key. With a larger gap the key may first have to be moved a little along x, so the edges of a crossing should be beveled.

## Can it jam?

A guide with two corners locks when its length is less than the friction coefficient μ times the larger of twice the lever arm of the push and the width of the body. Otherwise it never locks. This is the condition for drawers and for putting a peg into a hole (`two_corner_friction`). With μ = 0.35:

- **Key along x.** The disc is the guide, about 20.5 long. A push within 29 of the disc does not lock. With the disc in the middle and one hand at each end, it does not lock while neither hand pushes more than five times as hard as the other.
- **Slider.** The block is 38 long, so a push within 54 of it does not lock. The knob belongs on the block. In the drawn [Punchcard](../../lab/manifest/punchcard/README.md) a slider is a wide drawer without such a block.
- **Turning.** The bearings are round. They do not lock when the hand turns at a radius of more than about μ times 3, which is 1.
- **Finding a dock.** When the arms meet the edge of a recess they push the key into place if it is within about 2 of the dock. Otherwise the turn stops, and turning back is always free.

These are estimates for rigid parts with one coefficient of friction.

## Earlier work

Bounds for the position of a body with play in its guides, from bounds at a few points, are standard in tolerance analysis ([displacement polytopes](https://arxiv.org/abs/1607.08809)). Bar locks with a toothed cross that turns are known from ring binders and doors ([example](https://patents.google.com/patent/US4802352A/en)). A planner that can also certify that no path exists in all six directions of motion is described by [Zhang, Chiang and Yap](https://arxiv.org/abs/2407.05135). None of the sources found states that one leaning key and a card play every list of moves.

## What this does not cover

- Parts are rigid. A cheat needs a twist of 15 to 24 degrees between two cams. A solid shaft of radius 4 in PLA twists by about 3.5 degrees over 80 mm under 0.3 N m. This is an estimate.
- Each rule needs its own dock. Three pieces with two places need 12 docks, and the tray is about 156 long and 110 wide. The level bar needs half that length.
- A push is one place of one slider and can be undone.
- The tray shows all rules. It is a machine for any list of rules, and no interesting list is chosen here.
- No part has been printed and nobody has played it.

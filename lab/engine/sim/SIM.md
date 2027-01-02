# Friction rules checked by simulation
MuJoCo 4.2, rigid parts, real sizes at gap 0.35 mm. "Critical friction" = above it the part locks, however hard you push. Design value 0.5, worst case 0.6. All cases done; what was left out is at the end.

## Results
| Puzzle, move | How it is pushed | Critical friction | At 0.5 |
|---|---|---:|---|
| **Latchkey, first key**, slide along the arms, pushed in / pulled out | one finger, middle of the ring (22 / 28 mm over the plate) | 0.33 / 0.27 | **jams** |
| Latchkey, slide heel first, in / out | same | 0.31 / 0.36 | **jams** |
| Latchkey, slide ACROSS the arms, in / out | same | **0.15 / 0.15** beside walls, 0.22 / 0.38 on a bare plate | **jams** |
| Latchkey, across the arms, in / out | finger and thumb that hold it upright with 20 N mm, pressing 1 N | 0.50 / 0.43 | marginal |
| Latchkey, along the arms, in / out | same | over 1 / 1.0 | moves |
| **Key Bunch**, a tooth against the ring | pulling a key, as built | none: an upright flank never lifts | **stops**, lift the ring by hand |
| Key Bunch with 30 / 45 degree flanks | same | 0.57 / 0.40, or none when the ring is stopped at its other edge | moves / **jams** |
| **Stopper**, one finger on one cube, block tight in its lane | 703 pushes on 25 of the 173 blocks | 31% jam at 0.4, 40% at 0.5, 49% at 0.6 | **4 in 10 jam**, tip instead |
| Stopper, box tipped over an edge / over a corner | own weight | slides from 28 / 34 degrees | moves |
| **Freewheel**, one peg alone, foot under its lips | finger on the bell skirt / mushroom rim / top of a pin | 0.87 / 0.60 / 0.47 | moves / moves / **jams** |
| Freewheel, whole ring of 12 pushed by one peg, feet flat | slow push along the lane | none up to 0.6: 0.2 N at 0.3, 0.35 at 0.4, 0.5 at 0.5, 0.7 at 0.6 | moves |
| **Broken Heart**, turn the ring by one slice | finger on the rim, or thumb pressing 2 to 6 N on its face | 0.7 to 0.8 | moves |
| Broken Heart, flip a half while a hand squeezes with 5 / 15 N | finger at the rim, 30 to 40 mm from the axle line | none up to 0.6: 1.2 / 4.1 N at 0.5 | moves |
| Broken Heart, flip, finger near the axle line (20 mm from it, 36 from the cut) | same | 0.39 | **jams** |
| **New Latchkey key** (14 mm squares, low head), along / heel first | finger on the middle of the head | 1.1 / 1.5 | moves |
| New Latchkey key, ACROSS the arms, in | head, low / middle / top edge | 0.53 / 0.44 / 0.34 | moves / **jams** / **jams** |
| New Latchkey key, across, out | the tip, middle / end; the head, middle | 0.53 / 0.44; 0.30 | moves / **jams**; **jams** |
| **Caged Bird**, lift the cage by its top ring | straight up through the middle | over 1.2, weight only | moves |
| Caged Bird, same | 5 / 10 / 15 mm off the middle | 0.31 / 0.24 / 0.16 | **jams** |
| Caged Bird, lift by one bar / one collar / between two collars | one finger | 0.16 / 0.05 / 0.09 | **jams** |
| Caged Bird, turn a post, cage resting on its pin | finger and thumb at the head | none up to 0.6: 0.2 N each, 1.8 N when a hand leans 5 N on the cage | moves |
| Caged Bird, turn a post | one finger at the head / 35 mm up | 0.20 / 0.49 | **jams** |

## Latchkey, FIRST key (ring and 10 mm squares): what to change
Critical friction by height of the push over the plate face (walls are 5 mm high):

| Slide | 6 mm | 10 | 14 | 18 | 22 (ring middle, in) | 28 (ring middle, out) |
|---|---:|---:|---:|---:|---:|---:|
| along the arms, in | 1.2 | 0.85 | 0.62 | 0.44 | 0.33 | 0.24 |
| heel first, in | 0.81 | 0.56 | 0.44 | 0.36 | 0.31 | 0.26 |
| across, in, beside a back wall | 0.33 | 0.26 | 0.20 | 0.17 | 0.15 | 0.13 |
| across, out, beside a front wall | 0.38 | 0.29 | 0.24 | 0.20 | 0.15 | 0.15 |

So at 0.4 / 0.5 / 0.6 a one-finger push along the arms stops jamming below about 19 / 17 / 14 mm (in) and 16 / 14 / 12 mm (out). Across the arms there is **no** height above the walls that works: the foot is only the 9.2 mm width of the arms.

| Change (push at the ring's middle) | along in | heel in | across in | along out | heel out | across out |
|---|---:|---:|---:|---:|---:|---:|
| as built | 0.33 | 0.31 | 0.15 | 0.27 | 0.36 | 0.15 |
| ring 6 mm lower | 0.47 | 0.38 | 0.18 | 0.35 | 0.44 | 0.17 |
| ring 11 mm lower | 0.69 | 0.47 | 0.22 | 0.42 | 0.56 | 0.20 |
| round skirt of radius 14 on the wall tops | 0.38 | 0.60 | 0.27 | 0.35 | 0.45 | 0.20 |
| round skirt of radius 18 | 0.62 | 0.81 | 0.42 | 0.36 | 0.45 | 0.27 |
| skirt 14 and ring 11 lower | 0.78 | 1.2 | 0.45 | 0.47 | 0.62 | 0.33 |
| skirt 18 and ring 11 lower | 1.2 | 1.2 | **0.62** | 0.51 | 0.65 | 0.42 |

**Advice.** One finger on the ring will jam in dry PLA. The key has to be held between finger and thumb, and the page must say so. Make the ring a low knob (middle about 11 mm lower) with a round skirt of radius 14 to 18 that rides 0.3 mm over the front walls. That is the biggest gain. Pulled out, only the grip helps: give the thumb a flat face wide enough to hold the key upright. Wider arms (larger squares) raise every "across" number in proportion.

## Calibration: are the rules right?
| Rule | Formula | Measured / formula | Verdict |
|---|---|---:|---|
| 1, drawer 16 to 60 mm, 5 to 20 g, 2 to 20 N | L / 2e | 0.92 to 1.00 | right. Take 8% off for a short wide block |
| 1, captive square foot, handle at height h | L / 2h | 0.96 to 1.01 | right. h counts from the middle of the foot, not from the plate |
| 1, captive round foot under lips beside a 9 mm neck slot | diameter / 2h | 0.91 to 0.92 | a little too kind |
| 2, ramp, tip right under a 20 mm guide | tan((90-a)/2) | 1.00 to 1.01 | right: 0.58 at 30 degrees, 0.42 at 45, 0.27 at 60 |
| 2, same, tip 6 mm / 12 mm below its guide | same | 0.86 to 0.89 / 0.68 | **too kind**: a 45 degree ramp locks at 0.36 / 0.28, a 35 degree ramp 6 mm down at 0.47 |

Push force and weight change none of these numbers.

## Key Bunch: what to change
**The teeth never lift the ring as built.** The flank is upright, with only a 1.4 mm cut corner. The ring is stopped at friction 0.05, 0.3 and 0.5 alike. Lifted by hand to within 2 mm of the next step, the corner carries it the rest of the way at 0.3, but not at 0.5 (45 degrees on 45 degrees locks at 0.41).

| Flank angle from the sliding direction | 25 | 30 | 35 | 40 | 45 | 55 | 65 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Critical friction, ring stopped at the same edge | 0.64 | 0.57 | 0.51 | 0.46 | 0.40 | 0.31 | 0.22 |
| Critical friction, ring stopped at the opposite edge | none: it only leans | | | | | | |

If the other keys stop the ring at its other edge, 27 mm away, the tooth tips the ring (12 to 18 degrees in this model) and lifts it by 0.8 to 1.5 mm of the 4 at any friction. **Advice:** treat the ring as a part the player moves by hand, and say so on the page. Give it a grip. Do not count on sloped teeth: they would have to be 30 degrees, 7 mm long for a 4 mm step, and would still fail in half of the positions.

## Stopper: what to change
- A push jams when the finger is further off the middle of the lane than the block is long. One cube long and pushed one cube off the middle: 0.49. Pushes in line with the middle, or on a block two cubes long, one cube off (0.98), run free. So: push the cube nearest the middle, or tip.
- Tipping over an edge slides a block from 18 / 28 / 32 degrees at friction 0.3 / 0.5 / 0.6. Tipped over a corner, where the block lies on floor and wall, it needs 22 / 34 / 38. Tell players to tip over an **edge**.
- A block standing 2 high topples at 27 degrees and 3 high at 19, before it slides at 0.5. In the box the lid catches it, and then it can wedge. Tip back and tap.
- What helps most: say "tip and tap", as the page now does. A larger gap changes nothing here.
- In the model each block is in its tightest place, with walls or blocks on all four sides. In a part-empty box fewer pushes jam.

## Freewheel: what to change
- **The lane does not lock.** The bends only multiply a small drag. The push grows from 0.2 N to 0.7 N between friction 0.3 and 0.6 (3 g pegs, resting only on their own weight).
- **The peg that is pushed can lock**, by tipping. The bell is fine. The mushroom is right at 0.6 at its rim. The pin locks at 0.47 at its top, but at 10 mm over the floor it is as good as the bell. These are 0.1 to 0.2 better than the sums in the README.
- What helps most: lower mushrooms and pins. Critical friction is about 8 divided by the height of the finger over the tray floor, in mm. So 13 mm is the highest a finger should touch, and 10 mm feels good.
- Both effects multiply: at the mushroom's rim at 0.5 the push is about 6 times the ring's drag, near 3 N.

## Broken Heart: what to change
- **Turning the ring.** One finger is enough. Push at the rim of a slice: 0.1 to 0.4 N at 0.5 to 0.6. Thumb on the flat face: about 0.7 N for each N it presses at 0.5. At 0.8 it takes 12 N or more, at 1.1 it locks. So it is safe, but not by much.
- **Do slices cock? Yes, but they do not lock.** With a light thumb (2 N) a slice dips 3.6 degrees, with 6 N 5.6 degrees. That is 3 to 4 mm at the rim, and it will look and feel loose. Cause: 0.25 mm of air above and below the foot, and a narrow collar lip (14 to 22 mm) to rest on. What helps most: less air above and below the foot (0.15 mm), then a wider collar.
- **Flipping.** The squeeze rubs the two cut faces. The push is about 0.25 N for each N of squeeze at 0.5. It never locks at the rim.
- **Where not to push:** a finger close to the axle line tips the half instead of turning it. Critical friction by distance from the axle line / from the cut: 40/8 mm 1.0, 35/20 over 1.2, 30/30 0.69, 25/33 0.54, 20/36 0.39, 12/40 0.16. Keep the finger at least as far from the axle line as from the cut. The page should show the finger at the side tips of the heart.

## New Latchkey key
| Push | along the arms | heel first | across |
|---|---:|---:|---:|
| in, head, 1 mm up / middle / top edge | 1.4 / 1.1 / 0.9 | 1.5 / 1.5 / 1.3 | 0.53 / 0.44 / 0.34 |
| out, head, middle | 0.75 | 0.89 | 0.30 |
| out, turned over, tip middle / end | 1.2 / 1.0 | 1.1 / 0.8 | 0.53 / 0.44 |

Two to three times better than the first key. Along the arms it is now safe. **Across the arms it is still short of 0.6**, and the README's hand sums (0.54 and 0.75) are too kind there: walls on one side stop the lean sooner, and the foot is 13 mm wide.

**What helps most: a wider head.** Across the arms, pushed in, at the middle / 1 mm up: radius 13 gives 0.44 / 0.53, 16 gives 0.44 / 0.57, **19 gives 0.71 / 0.80**, 22 gives 0.75 / 0.93. At 19 mm the far edge comes to rest over the next wall. It hides more of the walls, so cut windows in it. Pulled out, nothing above the plate helps: push the tip, close to the plate.

## Caged Bird: what to change
Model: 5 levels, cage of 60 g, gap 0.35, every post with one open lane and level grooves **all the way round** at three levels. A real maze has shorter grooves, so it catches less often.

- **Lift only straight up, by the middle of the top ring.** Any sideways pull leans the cage 1.5 degrees. Then the collars wedge, and the top edge of a tall guide slips into a level groove and catches under the wall above.

| Critical friction | 20 degrees off at the ring (x / y) | one bar | one collar | between two collars |
|---|---:|---:|---:|---:|
| as built | 0.16 / 0.09 | 0.16 | 0.05 | 0.09 |
| edges cut 3 mm high, 0.8 in | 0.16 / 0.09 | 0.16 | 0.16 | 0.09 |
| posts without level grooves (no catching, friction only) | 0.24 / 0.16 | 0.24 | 0.16 | 0.16 |
| same, guides 45 mm high | 0.31 / 0.31 | 0.31 | 0.24 | 0.24 |

- No change tried here makes an off-centre lift safe. What helps most is the grip: a small ring or a hook on a loop that hangs free, so the pull goes through the middle by itself, and nothing on the collars that invites a finger. Taller guides come second.
- **Turn a post with finger and thumb.** One finger tips it in its hole. It locks at about 17 divided by the height of the finger over the base, in mm. A wide knob on the head asks for two fingers. The pin's 45 degree seat adds little.
- Not tested: whether the cage comes down by its own weight when it leans.

## Which rules are wrong
| WAVE6 rule | Verdict |
|---|---|
| 1, L / 2e | Right within 8%. For a foot, count e from the middle of the foot. Use the diameter less 9% for a round foot under side lips. "L >= 1.2 e" meets 0.6 with nothing to spare. |
| 1, used on a part with several posts or collars | **Too kind.** A three-post cage is far worse than one guide of the same height, and its edges can catch. |
| 2, ramp | Right only when the ramp touches close under the follower's guide. **Too kind** otherwise: 6 mm lower takes off 11 to 14%. "30 to 35 degrees" does not meet 0.6 in any case. |
| 3, row round a bend | Right in shape, **too strict** as a warning: 12 pegs round a whole ring take only 0.7 N at 0.6, because the load at the far end is so small. |
| 4, turning part | Right for the bearing, **too kind** for a tall post: one finger at height h over the hole locks it at about radius / h. |
| 5, tipping | Right over an edge. **Too kind** over a corner: add 6 degrees at 0.5. Topples earlier than it slides when height / length is over 1 / mu, as stated. |

## What the simulation leaves out
Parts are rigid: no bending, no springs, no clicks (the click springs of Broken Heart are not in the model). Friction is one number, the same at rest and moving. No layer lines, seams, first-layer lips, warping or wear. Most small bevels and rounded edges are left square. Round parts are cut into flats of 7.5 to 15 degrees. A finger is a force in one direction at one point, up to 10 or 20 N; it does not feel or correct. Weights are guesses (half-filled PLA). Critical values come from a search with steps of 0.01 to 0.08, and a part that creeps more slowly than about half the finger's speed counts as jammed. Nothing was compared with a real print.

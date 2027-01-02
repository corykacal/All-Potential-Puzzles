# Puzzle ideas that were dropped, and why

Read this before proposing a mechanism. Ideas that are still open are in [turning](puzzle_ideas_turning.md) and [sliding](puzzle_ideas_sliding.md). Counts come from small search programs unless a line says otherwise. Nothing was printed. "Exists" means a similar object was found, sometimes by title only.

## Lessons that hold for every puzzle

**Depth**
- **A long shortest solution does not prove a good puzzle.** Two rings of ten could need 33 pushes, yet pushing each ring until it clacked solved nearly one mix in four. Always test lazy play: fixed rhythms, random moves, and always taking the best-looking move.
- **Take the obstacles away and count again.** One 91-step Give Way board still needed 48 steps with no walls. Most of it was walking. Remove every wall that does nothing: one board went from 12 walls to 5 and kept its 13 steps.
- **When the goal is the tightest fit, the puzzle tends to come apart in a straight run.** Depth appears when the goal is one pose among equals and parts turn in place.
- Ask whether each part can be set on its own. If so there is no puzzle. Ask whether one recipe opens every seed. If so there is one puzzle.

**Motion**
- **Check full motion, not only steps.** Two parts moving at once took one design from 73 moves to 34, and a stop between clicks took another from 16 to 5.
- **Flat plates that cross at right angles lean.** A fork held by two slotted frames needed 35 slides on paper and 5 once a frame could lean six degrees, which ordinary clearance allows. Of 14 crossed plate pairs 6 failed a free tilt test, and one fell from 17 slides to 3. A proof about sliding says nothing about loose parts.
- A bar that can travel both ways through a crossing can also be twisted there. Hold it in a frame that slides.
- A ring or plate pushed far from its middle binds like a drawer. Put the knob in the middle or lengthen the guides.
- Bars that fall and block each other end in different places at different speeds: 16% of quarter turns in simulation. Falling parts must never touch each other.
- Square mouths jam falling tiles. Flare them. Bars turn on end in stepped slots. Round coins cannot.
- A piece of fence can touch the edge at most once, or it cuts the floor in two. A slot may branch but never close a loop, or a piece of plate falls out.

**Looks**
- Draw it in one colour early. Corner caps looked like knobs, and wheels could not be seen. Smooth relief and random ripples hide wrong positions, with steps under 1 mm.
- If the goal needs words, drop it. Hidden contacts mean blind probing.

## Joints to trust in PLA

Strengths are hand estimates.

| Joint | Verdict |
|---|---|
| Captive link with two cone pivots, printed in place, lying along the layers | Use. About 350 N straight, only 1.5 N m in twist. Print the links solid |
| V-ridge faces on elastic cord | Use. The cord stretches first. Set the tension section by section |
| Keyed axle through a ring wall, printed in place | Use with care. Fusing is the danger, not breaking |
| Snap pin printed lying down, pressed in separately | Use for anything that turns |
| Knuckle hinge in a chamfer | Prints easily but stands 2 to 3 mm proud |
| Ball joint | Reject. Nothing lines up exactly |
| Upright pins, thin living hinges, straps | Reject. They shear or crack |

## Print numbers

- Plan for a 0.4 mm nozzle, 0.2 mm layers, a 220 mm bed, one colour and no supports. Walls 1.2 mm or more, overhangs up to 45 degrees, bridges up to about 20 mm.
- Sliding gap 0.3 to 0.4 mm per side, press fit 0.1 to 0.15. Parts printed in place 0.35 to 0.45.
- A stop should overlap by 0.6 mm at least. Aim for 1.5 mm or more where parts can tilt.
- Play of 0.2 mm on a 24 mm seat is half a degree of tilt. Two degrees of click error is a good target for turning parts.
- Turning discs: 0.5 mm of bite clearance at 20 mm radius and 0.8 mm at 28 mm. Posts on 41 mm centres needed 0.65 mm. 0.35 mm seized when outlines were 0.25 mm too big.
- Tongues in a slotted plate bend less than 1 mm under 10 N if no longer than three 15 mm steps. One without a limit bent 4 mm.
- A level dovetail cannot be printed in an upright wall. Make that wall a separate flat panel.
- A surface meant to feel smooth wants slopes of 25 to 35 degrees.

## Turning parts

- **Nested rings that fold flat, without keyed axles:** 5 to 8 swings, and you cannot see what stops you.
- **Gears with missing teeth and a marble hole, meshed by hand:** three quarters could not be undone in one model, 3 to 5 strokes in another. The version with real tooth outlines is kept as Three's a Crowd.
- **Pins that lock rings in a barrel:** 5 to 9 twists, fiddly.
- **Twisty tower with uneven cuts:** no printable core.
- **Discs that drag each other after a full turn, twist vase, lost-motion stack:** one combination-lock trick.
- **Castle-edged rings sharing headroom:** the obvious move always wins.
- **Interleaved fingers on stacked rings:** they can never pass.
- **Moonstone laid flat:** 16 turns where the ball has 23. Good as a cheap test print.
- **Six crossing round rods:** Moonstone with a less visible win.
- **Crossing crescents:** exists as Moon Spinner and needs colour.
- **Trains on crossing hoops:** many curved parts, same as Freewheel.
- **A marble that couples two discs:** only adds restrictions, close to Dials.
- **One driver, many followers, one-crank clockwork, coprime gears:** no choices.
- **Gear heart:** keep turning and it solves itself.
- **Loose balls that block turns:** the state is hidden.
- **Closed chain of elbows, bead chain:** flops and jams, no clear stops.
- **Maze groove on a post, ring on a carved column:** just a maze, worked blind. ([rough picture](../../classics/ring_post/rough.png))
- **Opposed threads on one bolt, nut on a broken thread:** two things to vary, and it may bind.
- **Broken rings that close on spokes:** 1,100 designs, 4 to 15 strokes, never a step back.
- **Four sliding shards whose crack is the lock:** 25 million crack shapes, never a step back.
- **Two heart halves free to slide any way:** 12 million cuts, at most 3 strokes.
- **Nine square pillars with scooped sides:** works, 36 turns, but Dome looks better. Keep as a fallback for Dome.
- **Six bars with a picture on each side:** works, 26 turns, a flat Word Tower.
- **Holed discs that line up, wavy joints, telescoping dome, petals with an outline to match:** each part is set alone.
- **Petals that pivot shut, flower with notched hinges, lotus of bowls:** jam, or repeat Moonlock or Blackout.
- **Planets that swap suns, cog between suns:** a gear cannot touch two suns and still roll. 28 to 38 half laps but only 50 to 85 positions.
- **Geneva odometer, two-hand clock, camshaft table, winding wheels:** counting, or a goal nobody would guess.
- **Cam waves that cancel, moire slider, gear flower:** nothing resists, or every part can be zeroed directly.
- **Ring on a grooved ball:** 24 positions.
- **Ball on spherical gears, helical tracks:** risky mesh, or blind.

## Boxes, locks and trapped parts

- **Trapdoor** (two pairs of crossing plates over a marble): 31 to 69 clicks with 5 stops, a good mechanism, but the only reset is to reverse it. Strongbox, Hourglass and Maze Iris took over its idea.
- **Crossing bars that fall when tipped:** 74 to 135 rest positions, so mindless tipping wins.
- **Square lid with a maze at each corner, lid on four pegs:** reads slower than three mazes on one ring, or is one flat maze.
- **Two trapdoors as an airlock, flip-and-slide portcullis:** a weaker Hourglass.
- **Rods through a cube, crossing drawers, hidden crossed rods:** the contacts are buried. [Zigzaggu Drawers](https://i.materialise.com/en/shop/item/zigzaggu-drawers) exists.
- **Cabinet that swaps jewels:** plastic cannot enforce "every visit swaps".
- **Padlock with a sliding shackle:** every slider meets only the shackle.
- **Double doors with crossbars:** less to do than Strongbox.
- **Lever box where exactly one of three holds, lever frame, exchange machine:** the rule cannot be read, or 38 parts.
- **Cube of twelve sliding edge bars, crown of vertical sliders:** too few meetings.
- **Cube with gravity tumblers:** a jagged cube does not stand.
- **Nested sleeves, skeleton key through wards, sword in the stone:** common cylinder mazes.
- **Fork held by two crossed frames:** 35 slides, 5 once a frame leans.
- **Three closed cards through each other:** they can never part.
- **Knobbly sticks side by side in a ring:** the knobs collide outside it. Stacked face to face they became Key Bunch. A round mast version reached 9 slides.
- **Smooth wavy slats in one ring:** at most 11 slides.
- **Key facing backwards in its keyhole:** at most 7 moves.
- **Key that turns slotted discs:** 15 slides without branches, 18 with two keys.
- **Spanner that turns nuts, hook that swallows posts:** one nut or one post is the most ever needed.
- **Trapped puck that pushes turnstiles:** up to 82 steps but many small parts, and [Turnstile](https://mypuzzlecollection.blogspot.com/2014/01/turnstile.html) exists. First reserve of its group.
- **Picture that falls when any pin is pulled, cord and beads, leash round posts:** slow to rewind, slips, and no solver can prove the shortest way.
- **Toothed ring on a tower, ring on turning discs, plate on three bars, inchworm on keyholes:** blind, or one forced corridor.
- **Two toothed plates at right angles, one pattern only:** [Cast Keyhole](https://www.puzzlemaster.ca/browse/metalpuzzles/metal/8577-cast-keyhole) exists and leaning cheats it. See Deadlock for the generated version.
- **Jack in a slotted cube, holonomy maze, star wheel round islands:** exist, or need supports, or slip.
- **Bent nails:** they move every way at once, so nothing can be proved.

## Gravity, marbles and weights

- **Hourglass with loose bars that block each other:** 14 quarter turns each way, but 16% of turns end differently from the solver.
- **Two-way Think-a-Dot:** up to 20 turns, 200 mm tall, no undo and no visible progress.
- **Long and short grains:** the best goal of its group, but boards need only 1 to 7 turns.
- **One-sided tipping bridges:** 8 to 12 crossings. Flipside is the better form.
- **Turntables in a tray, wobbly paving stones:** always a simple path of 8 steps or fewer.
- **Ball that props a door, slope that sorts rough from smooth:** friction does not repeat.
- **Gentle tip for the ball, steep for the floor:** one trick on every floor.
- **Egg that stands when the marble is home:** a lovely finish with no puzzle. Use it as another puzzle's ending.
- **Lock picked by dropping a marble through leaves:** best sound of all, but seven leaves come down to two small numbers, and a hard shake opens it once in 64 tries.
- **Ball-sort barrel, gumball stack, geared Ferris wheels, pendulum gates, marble tube:** a weak goal, a straight path, or no decisions.
- **Marble riding wheels to a central drop:** up to 29 moves, but Elbow Room has a clearer exit.
- **Jackpot cup:** 2 to 4 drops, deep cases are counters.
- **Self-resetting domino run:** 27 or more parts.
- **Hourglass barrel, tumbler cube:** every joint solves alone, or the pins are hidden.
- **Blind full-tilt maze, tilt-cage maze:** fail when a player stops the marble halfway.
- **Plate, mobile or egg that balances:** a fuzzy win. Comeback fixes this with whole-unit weights on a triangular grid.
- **Loose weights on a hexagon:** 60 orders to try. Grew into Comeback.

## Loops, tracks and boards

- **Crossing loops with one low arch:** two rings of ten never need more than 15 pushes. Good as a starter for Freewheel.
- **Freewheel with doors at different crossings:** more than one mix in ten cannot be solved.
- **Two racetracks joined by a sliding bolt:** strong reserve, 23 moves, but the bolt is a confusing third place.
- **Three belts round a sphere:** opposite pegs stay opposite, 7,560 arrangements.
- **Roundhouse with spokes, stepped bays with one peg too many:** only digging, or at most 13 moves.
- **Chain that turns round in a loop:** 82 positions.
- **A rotor at every crossing of a knot:** three or more rotors multiply the fit risk.
- **Geared rings and a revolving door, ring with a passing bay:** cranking or bubble sort solves it.
- **Peg track with a twist:** the twisted groove cannot be split into two printable halves.
- **Two fixed shuffles of twelve pegs:** no small moves, so blind trial.
- **Cords braided round pegs:** fiddly, and undoing the last crossing always works.
- **Toothed pucks on a toothed track:** lose mesh at every crossing.
- **One empty cell with shaped gaps, cars under cars, sidings:** ordinary or well known.
- **One ring opens the other's door:** the rule is hidden.
- **Clover with its knob as a low roof:** at most 26% of arrangements can be reached.
- **Geared key that rolls round blocks:** reserve, 32 to 92 steps, but it must cross from rack to rack.
- **Drawers where one pops another:** 16 pushes, 5 once a drawer stops between clicks.
- **Sofa out of a house, sofa through three rooms:** 4,856 plans without a forced detour, and 3 changes of direction in the best of 1,949.
- **Pin among notched wheels:** 26 steps with two choices each and 20 parts.
- **Two half-moons into a round bay:** two separate walks.
- **Square peg on a wandering groove:** loops held 1, 3 or 5 squares, always odd as the theorem says, but one sweep finds them. A desk toy.

## Building and folding

- **Three bars pinned to each other without a core:** wobbled 1.3 to 1.9 mm when closed. Snug replaced it.
- **Knobbly brick that rebuilds smooth:** at most 2 of 6 sides turned knobbly in 162 packings.
- **Arrow through heart halves:** 42 moves but at most 8 mm of retreat, so a corridor.
- **Heart from two identical halves:** 4 slides solid, 9 with hidden voids.
- **Four identical pieces round a marble, Slothouber-Graatsma box, two-piece screw cube:** one trick that no seed changes.
- **Ship in a bottle, planks that hold each other up, puzzle ring:** fiddly, two orders only, or needs supports.
- **3, 4, 5 cubes into 6:** one fixed puzzle.
- **One block through many holes:** the goal needs explaining, and at most three holes needed different views.
- **Plank bridge:** one pile in about 20,000 stands, and rough faces let 24 stand.
- **One 32-cube snake that is a heart or a block:** the best reserve. Two chains make each shape in exactly one way, but it means stringing 27 parts and one stage is blind trial.
- **Chain that folds into its own case, gap chain, carpenter's ruler:** too little choice, or arithmetic.
- **Blades in a handle, two snakes into a cube, ball snake:** hidden rules, floppy, or the skin gives it away.
- **Inside-out 2 x 2 x 2:** the answer is always "flip every hinge". A starter for Turncoat.
- **Thick flexagon, thick origami, map folding, Rubik's Magic relatives:** thickness fights the hinges.
- **Kaleidocycle, rotating squares, overlapping flaps:** nothing to solve, a plain maze, or shallow.
- **Knot snake with four-position joints:** hundreds of closures, so no insight.

## Touch and hidden state

- **Marble in a closed box with an unknown start:** shaking solves small ones.
- **Mastermind cryptex, tension lock, safe wheel pack, open combination lock, shell cups:** changing one thing at a time always wins, or one recipe opens every seed.
- **Flute bottle, tongs:** Talon with more parts.
- **Minesweeper by piston depth, coin balance, Hamming lock:** the hardware cannot check the win or the limit.
- **Key that takes marks:** every tooth falls in two or three tries. Grew into Locksmith.
- **Globe behind a window, rods that sweep a marble, probe on a gantry, click rings:** plain scanning finds it.
- **Turret where each reading swaps two parts:** simple sorting always works.
- **Hidden track switches, mystery tube, blind cage:** eight combinations, or friction decides.

## Theorems that did not become objects

- **Dirac belt, burnt pancakes:** not turning the block is an honour rule.
- **Rational tangle, elastic net:** undoing the last crossing always works.
- **Three pucks right and the rest follow:** one board, no seeds.
- **Bracing a floppy grid:** any useful brace helps, so greedy play wins.
- **Parts that only move all at once, secret twins, three-knife frame:** one trick.
- **Squared rectangles, 27 bricks, two squares removed:** loose packings or too close to Breakwater.
- **Wobbly table, self-righting egg, rolling body with a chosen path:** over in seconds, or uncertain physics.
- **Vanishing-area block:** the hidden sliver is as thin as print clearance.
- **Four-colour rotors, necklace split, geared Lights Out:** the goal needs explaining, or a spring at every node.
- **Möbius maze:** cannot print without supports.

Pairs of results that were tried together and rejected: crossbar with falling tilts (3 to 5 flips), crossbar with hand spokes (no spoke ever had to come back out), wire projection with lane plates (the pin moved only 6 to 8 times).

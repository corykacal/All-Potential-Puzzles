# Working on Workshop engines

Work from the repository root. Read the [project rules](../AGENTS.md) and
[player guide](../guides/workshop.md). See [Workshop style](../guides/workshop_style.md)
for presentation and [Workshop kits](../guides/workshop_kits.md) for reuse.
Keep the browser build offline and runnable directly from [index.html](index.html).

## Make it pick up and play

Use [Relay](relay.js) as the benchmark. A ring caught on a frame suggests
both the action and the goal. Someone can recognize success the moment the
ring comes free. Keep the challenge in solving the puzzle. The first action
and the win should be easy to recognize.

Before building, describe what a first-time player sees, can touch, might
try and will recognize as solved. If the answer starts with reading a manual,
sketch another physical version of the same rule. Try a captive part, a
recognizable missing shape, or a fit that gives immediate feedback. Prefer
the simplest version that still expresses the proven behavior.

When a genuinely different rule needs explanation, keep it to a short cue
or a picture. Record what the hardware enforces and what a player must
remember. Ask a new player to show the goal and a legal move without coaching
when a kit is available. State when that has not been tested.

## Take a puzzle off the website

Add its id to `retired` in [workshop.js](workshop.js) and remove its card and row
from the [readme](../README.md). Keep the engine, its script tag and its tests.
Saved recipes and full puzzle links still need them. A short link such as `#loop`
then opens Relay with a note. Delete the id to bring the puzzle back.

## Decide what the seed should build

Trace the seed to the player's choices. The original Roll and Tilt engines
built their bridges or walls once, outside `build`. Roll sampled die faces
and Tilt sampled puck positions. The solver could certify a new distance
while every print still offered the same paths. A setup sheet hid how much
the player had to remember.

If the routes are the puzzle, generate the playable connections from the
seed. Pass that board to the solver, hints, animation, diagrams and mesh
builder. Scope cached searches to the board and goal. If the play is about
rearranging a fixed inventory, as in Breakwater, follow the
[reusable kit workflow](../guides/workshop_kits.md) instead.

Check both sources of variation separately.

- Hold difficulty, rules and print settings fixed. Sample several seeds and
  compare the **reachable connections** after accounting for rotations and
  reflections. Ignore labels, colors, part order and start or goal markers.
  Moving a marker on an unchanged maze fails this check. Confirm the new
  routes exist in the exported geometry.
- Hold seed and dimensions fixed. Independently solve each difficulty and
  check the promised ordering. Count every allowed start and finish. For
  example, if Roll asks for one on top, test all four starting rotations
  and accept any finish with six on top at the goal. A convenient camera
  angle must never become a hidden rule.

## Start with a behavior

Find the claim in the [research index](../research/README.md). Run
`python -B lab/catalog.py crossgrain_moves --related` with the relevant ID.
Record one small example, its expected result, what counts as a move, which
actions are free and what the player must enforce. Test a failure too.

For each claimed physical move, show how the pieces get into position,
traverse the move and finish. For a claimed minimum, also consider off-route
motion. Try lifting, simultaneous motion, reversed parts and partial strokes.
The [lifting argument](../research/background/lifting.md) separates those obligations.
State where the proof stops and measured fit would be needed.

## Build one repeatable instance

Register the family in `PuzzleLab.engines`. Follow [core.js](core.js) for
`defaults(level, size)`, fields and `build(params, level, seed)`. Keep print
dimensions separate from puzzle rules. Use the seeded generator, validate
recipe data and preserve replay of supported versions. Drive the parts,
layout, score, instructions, diagrams and walkthrough from the same result.
Test repeat generation after building another seed. When replacing a fixed
board, preserve the old generator for supported recipes and shared links.
Check a saved example against its original layout, markings and legal moves.

For example, run this in Node from the root to check a generated route
against a forward search.

```js
const assert = require("node:assert/strict");
for (const name of ["geometry", "core", "sliders"]) require("./docs/" + name + ".js");
const r = PuzzleLab.generate("sliders", 1, 1, 42, {}, "none");
const distance = PuzzleLab.engines.sliders.solve(r.layout.side, r.layout).length;
assert.equal(distance, r.path.length);
```

When offering levels, hold size fixed and report the shortest solution as
**solver length**. Openings and the number of shortest orders measure how
strict the target is. They have not been shown to predict human difficulty. Recheck several seeds
independently, as in [Sliders](../test_slider_levels.js). Report search caps
and distinguish sampled results from exhaustive ones. Avoid claims about
human solving time without player trials.

## Verify the physical kit

- Build actual solids in millimeters. Use [geometry.js](geometry.js) for
  local part meshes, assembly transforms and print placement. Check closed,
  consistently oriented shells, positive volume, part separation and
  clearances. Recheck the exported [STL](../test_generator.js) and
  [3MF](../test_three_mf.js) coordinates after rounding.
- Replay the solver trace with the same rigid parts. Include intermediate
  poses for lifts, turns, insertion and release. Check collisions between
  stops, final alignment and the reverse assembly when applicable. Exercise
  [motion](motion.js) and the [player controls](../test_player.js).
- **Require a digital drop test.** Shuffle anonymous single-color exported
  solids, rotate them and turn reversible pieces over. Recover the inventory,
  orientation, playable start and goal from the solids alone for a board
  with permanent endpoints. Allow the challenge sheet when it defines the
  variable setup or goal of a shared kit. Withhold saved poses, solution and
  recipe until comparison. Replay from the recovered start, check the win
  and reset again. Accept interchangeable copies. Reject a near miss. See
  [Crossgrain](../test_comb.js) and [Relay](../test_relay_reset.js).
  Report impact resistance separately if physically tested.
- Keep instructions off playing surfaces. Use simple physical symbols for
  permanent endpoints. Check that a symbol cannot catch a moving piece.
  Put variable layouts of shared kits on the [PDF](challenge-pdf.js).
  Check the start, goal, orientation and rules
  without revealing the solution. Run [the PDF tests](../test_pdf.js).
  For reuse claims, compare actual solids and quantities across challenges,
  including fitted lids, notches and engravings, as in [test_kits.js](../test_kits.js).

## Make the first play easy to print

Every family and rule needs **How to play** with **Print how to play**
next to its heading. Generate a short numbered list from the selected
instance. Show the first action, the constraint that matters and the visible
finish. Use a setup picture and a goal or move example large enough for
paper. A reader must be able to follow the steps without the browser,
color names, a manual or solution spoilers. Test the print view, including
the largest supported board. For kits with a downloadable challenge sheet,
compare both versions at the same seed.

Keep the steps in [play-steps.js](play-steps.js). Register board diagrams
in [diagrams.js](diagrams.js) or generate the two static model views in
[play-pictures.js](play-pictures.js). Extend
[test_play_steps.js](../test_play_steps.js) and, where applicable,
[test_pdf.js](../test_pdf.js).

## Before handoff

Use Node 22.2+ and run `node --test --test-concurrency=1 "test_*.js"`.
Follow the [repository checks](../CONTRIBUTING.md#checks) for related research
and shared Research Kit code. Keep tests in memory. Leave generated meshes,
captures and build copies out of the site. Report the recipe, results,
counterexamples and any skipped checks.

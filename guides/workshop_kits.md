# Adding a reusable puzzle kit

A player should be able to print a kit once, scatter its pieces and start a fresh challenge using just the pieces and one sheet. Start with the [player’s kit guide](kits.md) and the [Workshop style guide](workshop_style.md).

## Decide what the player keeps

First decide what should vary. In Breakwater, rearranging the same pieces **is** the challenge. A fresh picture gives the kit a new game. In a maze or rolling track, the walls and connections are design choices. A generator that always prints one board and randomizes only the required pose misses that opportunity. Generate the routes, give the board its own start and finish cues, and tell players which loose pieces they can keep.

List every solid, including gauges, pins and stands. For each control, compare the inventory before and after the change at the same physical dimensions. Include tooth profiles, cut positions, handedness, clearances, labels and the quantity of each shape. A matching bounding box proves very little.

| What changed | What to offer | Example |
| --- | --- | --- |
| Only the starting positions, rules or goal diagram | **New challenge** and **Download challenge PDF** | [Breakwater / Posts](../docs/breakwater.js) shows both patterns on the sheet. [Toggles](../docs/toggles.js) switches rules. |
| Some parts are still usable | Offer **New puzzle**, name what to keep and provide individual STL or 3MF downloads for the rest. | On a new [Roll](../docs/roll.js) track, keep a die of the same pitch. On a new [Tilt](../docs/tilt.js) tray, keep pucks of the same pitch and clearance. |
| The set changes or compatibility is unverified | **New puzzle** with a matching plate and sheet | [Interlocks](../docs/blocks.js) can change the shape of every piece. |

Keep the claim narrow. Standard Sliders uses a 6 × 6 tray with 11 bars including four triples. A custom setting can change the inventory. Compare the actual pitch chosen by [Auto](../docs/print-fit.js) and the other print dimensions.

## Build one kit and vary the challenge

1. In the engine’s `build(params, level, seed)`, separate the fixed parts from the play state. Set `reusable: true` only for settings that preserve the kit across seeds and levels. [Workshop](../docs/workshop.js) reads this flag in `kit(r)`. Update its hardware description, the reuse message and [guides/kits.md](kits.md) together.
2. For Breakwater / Posts, put the start and goal on the sheet. The same square tile with its integral dot works in both modes. For [Moving dot](dot.md), show the two different dot locations and count swaps and turns. For Fixed dot, mark the open paths. Under Protected, check open edges **before** each forward move. Replay the path to the exact Win diagram. Reject an empty search or unsupported range with an actionable message.
3. Use `PuzzleLab.random(seed)` for reproducible choices. Save the full [recipe](../docs/core.js) including family, form, level, seed, size, params, mark and layout. Rebuild it and compare the layout. If a seed just chooses a solution path, offer the rule as the challenge selector.
4. Keep variable setup marks and solutions off the playing surface. Use a tactile rim feature for orientation. [Breakwater’s tray](../docs/reset.js) has one V-notch at the top of both diagrams. Put identification including **ALL POTENTIAL PUZZLES** underneath via [labels.js](../docs/labels.js). On a shared kit, even `specs` should omit the seed, difficulty and variable rules.

### Example in the Workshop browser console

```js
const options = { board: "7 × 7", mode: "Moving dot" };
const build = (level, seed) =>
  PuzzleLab.generate("breakwater", level, 1, seed, options, "specs", "posts");
const a = build(1, 42), b = build(3, 979);
console.assert(a.parts.length === b.parts.length && a.layout.start !== b.layout.start);

const diagrams = document.createElement("div");
PuzzleDiagrams(b, diagrams);
const bytes = await challengePDF(b, {
  hardware: "Breakwater / Posts · 7 × 7 · " + b.recipe.params.pitch + " mm pitch",
  challenge: "Arrange the tiles to match Start. Check the final pattern against Win.",
  diagrams
});
console.log(bytes.byteLength);
```

## Make the sheet sufficient for play

Supply `startText`, `winText`, `rules` and a measured `difficulty` where appropriate. For board puzzles, return `diagrams: [start, goal]` and register a renderer in [diagrams.js](../docs/diagrams.js). Use two square SVGs, with outlines, shapes and symbols readable in grayscale. Show every required placement. If finding the initial packing is itself the challenge, show only the fixed pieces and say which pieces the player packs. Keep solution moves out of [the PDF](../docs/challenge-pdf.js).

[Toggles](../test_toggles.js) always moves from A on to B on in six turns. Open requires an inward peg. Shell also requires an outward peg. Restricted allows both rows on only with one inward peg each. These rules admit 684, 648 and 36 shortest orders respectively. Name the rule on the sheet and show how to check by eye. The four bars are optional. Test the seven-piece kit separately from the full plate. The shortest length alone cannot distinguish them.

Pair **Print how to play** at the heading with **Download challenge PDF** under the design controls. Both routes should use the same short numbered steps, rule, seed and pictures. Use the print preview to check scale, legibility and page count. Keep the solution collapsed and out of the printout.

## Verify before publishing

Run the relevant tests from the repository root and add cases for the new kit.

- `node test_kits.js` compares individual meshes across seeds, levels, rules and label modes. Compare loose parts as a multiset under physically possible rotations. Check the tray, label and checker exactly. Include a case where compatibility must fail.
- For partial reuse, test both claims. Compare the loose solids you promise players can keep. Separately verify that the [generated connections change](../docs/AGENTS.md#decide-what-the-seed-should-build) on boards advertised as new. Use the original loose pieces on the second board and check setup, moves and reset.
- `node test_recovery.js` and `node test_forms.js` exercise digital recovery. Shuffle and rotate intact, uncolored parts, discard file names and use the sheet to recover orientation, start and goal. Check that a wrong arrangement fails the physical check where applicable.
- `node test_pdf.js` checks the exported page. Open the actual PDF at the largest board size. Verify orientation, readable diagrams, rule, seed or selector, kit identity, and no clipping or solution. Exercise invalid filters and recipe mismatch too.

Report digital checks separately from physical print fit, real impact resistance and first-time player trials.

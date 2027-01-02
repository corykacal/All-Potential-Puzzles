# Add Pockets to the Workshop

```sh
node lab/snake-cube/site/pockets/install.js docs --tests .
```

Run it from the repository root. It copies eight files into `docs/` and adds the lines below to shared files. A second run changes nothing. It works before or after `site/snake/install.js`. Leave out `--tests .` to keep the root tests as they are. `test_play_steps.js` lists every family by name, so it fails until its line is added.

If a shared file has changed so much that the script can't find the line it looks for, it stops with the file name before it writes anything. Then make the edits by hand from this list.

## New files in docs/

| File | What it does | Comes from |
| --- | --- | --- |
| `pockets-game.js` | Rules, exact solver, board generator | `lab/snake-cube/pockets/pockets.js` |
| `pockets-shapes.js` | The six outlines | `lab/snake-cube/pockets/pockets-shapes.js` |
| `pockets-mesh.js` | Board, cube, pegs and posts as solids | `lab/snake-cube/pockets/pockets-mesh.js` |
| `pockets.js` | The family: settings, walkthrough, tipping, texts | here |
| `pockets-art.js` | Start and Win pictures, cube faces for the pad | here |
| `pockets-play.js` | Try it | here |
| `pockets.css` | Layout of the Try it panel | here |
| `icons/pockets.png` | Picker icon | `lab/snake-cube/pictures/icon-pockets.png` |

## Lines added to shared files

| File | Where | What |
| --- | --- | --- |
| `index.html` | after `play.css` | link to `pockets.css` |
| `index.html` | after `quilt.js` | five scripts, in this order: game, shapes, mesh, engine, art |
| `index.html` | after `quilt-play.js` | `pockets-play.js` |
| `index.html` | before `#quiltPanel` | the Try it panel, `#pocketsPanel` |
| `workshop.js` | after `new QuiltPlay` | `new PocketsPlay(player,viewer)` |
| `workshop.js` | `resetView` | starting camera |
| `workshop.js` | `notes` | text under Puzzle generation |
| `workshop.js` | `render`, two lines | draw the panel, then stop when it is in use |
| `workshop.js` | `show`, two lines | board summary, darker pockets in the preview |
| `tilt-play.js` | the line that hides the Try it tab | keep the tab for Pockets |
| `motion.js` | `pose` | use the family's own motion |
| `player.js` | `measure` | one fixed camera frame per board |
| `labels.js` | before Roll | three lines on the underside |
| `play-steps.js` | before Sliders | four play steps |
| `diagrams.js` | `PuzzleDiagrams` | Start and Win pictures |
| `challenge-pdf.js` | before the Blackout check | refuse a sheet without both pictures |
| `workshop.css` | after the Quilt icon | the picker icon |

`options.js` needs no edit. The settings come from the engine's own `limits`.

With `--tests`, one line each goes into `test_play_steps.js`, `test_kits.js` and `test_pdf.js`.

## Rows for the guides

The script leaves these files alone.

`README.md`, pictures (copy `lab/snake-cube/pictures/card-pockets.png` to `art/puzzles/pockets.png`) and table. The question links the rolling notes.

```md
<a href="https://corykacal.github.io/All-Potential-Puzzles/#pockets"><img width="256" src="art/puzzles/pockets.png" alt="Pockets. Fill all six pockets."></a>
| **Pockets** | Roll an empty cube over six pegs until every pocket is full. | [Which cells can a rolling cube reach, and how is it turned there?](research/puzzles/rolling_mission.md) | [pockets.js](docs/pockets.js) |
```

`WORKSHOP.md`, the list and the table of levels:

```md
| [Pockets](https://corykacal.github.io/All-Potential-Puzzles/#pockets) | Put the cube on the star, star pocket down. Roll it over its edges. A peg goes in when its own empty pocket lands on it. Win when all six are in. Use **Try it** to practice. |
| Pockets, minimum rolls | 12 | 18 | 23 | 28 |
```

`KITS.md`:

```md
| [Pockets](https://corykacal.github.io/All-Potential-Puzzles/#pockets) | Copy the pegs and posts from the sheet. Put the cube on the star with the star pocket down, any way round. | One board, one cube, six pegs and four posts play every 4 × 4 challenge. Unused posts stay in the box. A 5 × 5 board is a new board for the same cube, pegs and posts. |
```

## Limits worth knowing

- The square width menu starts at 35 mm. `PocketsMesh.kit` takes 34 too, but fails there with the widest clearance, 0.60 mm.
- The plate for a 4 × 4 kit fits a 220 mm bed at 36 mm. Wider squares and the 5 × 5 board need a larger bed or two plates.

## Tests

```sh
node lab/snake-cube/site/test_pockets_site.js             # patches a temporary copy of docs/
node lab/snake-cube/site/test_pockets_site.js --browser   # the same, then plays whole boards in Chromium
```

# Add Loom to the Workshop

```sh
node lab/loom/site/install.js docs --tests .
```

Run it from the repository root. It copies nine files into `docs/` and adds the lines below to shared files. A second run changes nothing. It works before or after the Drawers installer. Leave out `--tests .` to keep the root tests as they are.

If a shared file has changed so much that the script can't find the line it looks for, it stops with the file name before it writes anything. Then make the edits by hand from this list.

**Loom is not One Maze:** in Loom the player holds the maze itself, a flat fish, and slides several loose floats one by one, while in One Maze three bars are linked by fixed combs over one maze. There is no One Maze folder here yet, only its proof in `proofs/OneMaze.lean`.

## New files in docs/

| File | What it does | Comes from |
| --- | --- | --- |
| `crossed-rules.js` | Rules shared with Drawers, the same file | `lab/flush-drawers/rules.js` |
| `loom-rules.js` | Moves and exact solver | `lab/loom/rules.js`, one line changed by the installer |
| `loom-mesh.js` | Printable parts | `lab/loom/loom-mesh.js` |
| `loom-cards.js` | Card maker | `lab/loom/loom.js` |
| `loom-fish.js` | Shape of the fish | `lab/loom/fish.js` |
| `loom-art.js` | The drawing of fish, floats and rods | here |
| `loom-page.js` | The family: list of fish, levels, game, texts | here |
| `loom-play.js` | Playing by hand, pictures for How to play | here |
| `loom.css` | Layout | here |
| `icons/loom.png` | Picker icon | `icon.png` here, once it exists |

## Lines added to shared files

| File | Where | What |
| --- | --- | --- |
| `index.html` | after `rig-play.css` | link to `loom.css` |
| `index.html` | after `keybunch.js` | `crossed-rules.js`, unless Drawers brought it |
| `index.html` | before `play-steps.js` | six scripts, in this order: rules, mesh, cards, fish, art, page |
| `index.html` | before `workshop.js` | `loom-play.js` |
| `workshop.js` | after the line that sets the first level | Loom opens on Easy |
| `workshop.css` | after the Key Bunch icon | the picker icon |
| `test_play_steps.js` | before the list of families, with `--tests` only | check the four steps |

Nothing else in the shared scripts changes. `loom-play.js` wraps the play list, the solution player and the picture maker from outside and passes every other puzzle on untouched.

## Tests

```sh
node lab/loom/site/test_loom_site.js              # patches docs/ in memory and plays there
node lab/loom/site/test_loom_site.js --serve 8123 # shows the patched website without writing a file
```

The test checks 200 random pushes on two fish against `rules.js` and against the walls read straight from the map, and notices one missing wall. It plays every stored solution, checks that no fish can back out past the latches, and that a leg in the drawing meets a wall exactly where the rules stop it. It drags the fish and the floats on a stand-in for the page. How a real finger or a real print feels is not tested.

## Unfinished

- **Parts to print.** `loom-mesh.js` draws a frame for six rows, the fish has five. Until it has five, only the fish is a solid and the page offers no download. Next step: once `LoomMesh.rows` is 5, return the whole kit from `build` in `loom-page.js`.
- **Fish.** Eight dealt fish are stored in `loom-page.js`. If `LoomFish.samples` exists, the page takes that list instead.
- **Look.** The page has not been seen in a browser or on paper yet. Next step: 320, 390 and desktop width, then the printed How to play in gray.

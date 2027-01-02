# Snake in the Workshop

```
node lab/snake-cube/site/snake/install.js docs --tests .
node lab/snake-cube/site/test_snake_site.js
```

`install.js` takes the path of a docs folder. It copies the files below and adds lines to shared files. Every edit inserts whole lines next to one line that it recognises and leaves as it is. All places are looked up before anything is written. If one of them has changed, the script stops with the file name and the line it expected, and no file is touched. A second run changes nothing. It can run before or after the Pockets installer.

`--tests .` also adds the family to the repository's own tests and gives the icon script its pose. Leave it out to patch a docs folder alone.

## New files in docs/

| File | From | Job |
|---|---|---|
| snake-search.js | shape-snake/snake.js | counts folds, grades, searches |
| snake-motion.js | shape-snake/snake-motion.js | replays and finds hand moves |
| snake-mesh.js | shape-snake/snake-mesh.js | cubes, tray, cord length |
| snake-catalog.js | build_catalog.js | the chains, one row each, with a folding route |
| snake.js | here | `PuzzleLab.engines.snake` |
| snake-pictures.js | here | Start and Win drawings, menu pictures |
| snake-play.js, snake.css | here | picture menu and drawing panel |
| icons/snake.png | art/render_workshop_icons.py | menu icon |

`snake-search.js` and `snake-motion.js` are copied inside a function wrapper. The drawing panel reads their source from it to start a worker, which also works when the page is opened as a file. Where workers are not allowed the same search runs in 30 ms slices on the page.

## Edits to shared files

| File | Edit |
|---|---|
| index.html | stylesheet and seven script tags |
| workshop.js | start the panel, camera angle, note, pass the picture on, menu entries for the red and the blue cubes, hide levels where there is one chain, three text lines, exploded view, open a recipe |
| player.js | camera for the whole route, colours of the turning cubes |
| motion.js, labels.js | hand over to the engine |
| play-steps.js | the four steps |
| diagrams.js | hand over to `SnakePictures` |
| challenge-pdf.js | refuse a sheet without both pictures |
| workshop.css | icon line |

`options.js` needs no edit.

## Choices

- The default picture is the heart. All its chains fold into it in exactly one way, counted up to the heart's own symmetry. Boat, Umbrella, Key and Letter E have two ways. The page says so next to the score.
- The level takes a quarter of a picture's chains, sorted by dead ends. The seed picks one. A picture with one chain shows no levels.
- The front of the picture is red and the rest is blue. The brick is then a jumble, and a finished picture shows one clean red face. The colours are a hint, so printing in one colour makes a harder puzzle. No drawing on the sheet reads the order of the chain.
- The picture menu runs from easy to hard, by the dead ends of the middle chain of each picture, and shows how many ways there are to fold it. The heart comes late in it, but stays the default.
- The heart has 18 squares on its front. That is too few for round shoulders, so its tray has a smooth heart outline around the stepped hollow. Other pictures keep a tray that follows their steps.
- The empty goal tray lies beside the brick in the Start view and beside the picture in the Win view.
- The number in a cube's name is its place on the cord. The print plate runs in the same order, row by row.
- Recipes keep the picture name, or for a drawing its rows, the chain and the folding route. Opening one counts the folds again and replays the route. A damaged one is refused.

## More chains

`node build_catalog.js --more FILE` adds lines `shape TURNS`, for example from `../../shape-snake/search.cpp`. It keeps the chains with the fewest folds for each picture and finds a route for each, a few seconds per chain. Then run the installer again.

## Edits with `--tests .`

| File | Edit |
|---|---|
| test_play_steps.js | the four steps of the heart. This test lists every family, so it fails until its line is there |
| test_pdf.js | sheets for heart, giraffe and chair |
| art/icon_models.js, art/render_workshop_icons.py | pose and angle, so that the icon script draws the heart and not the brick |

`icons/snake.png` is the same picture as `../../pictures/icon-snake.png`, which goes with the readme card `card-snake.png`.

## Rows for the guides

The script leaves these files alone.

`README.md`, after copying `lab/snake-cube/pictures/card-snake.png` to `art/puzzles/snake.png`:

```md
<a href="https://corykacal.github.io/All-Potential-Puzzles/#snake"><img width="256" src="art/puzzles/snake.png" alt="Snake. Fold a brick into a heart."></a>
| **Snake** | Unfold a brick of 36 cubes on one cord and fold it into a heart. | [Can one chain close into two given shapes?](research/background/folding.md) | [snake.js](docs/snake.js) |
```

`guides/workshop.md`, the list and the table of levels:

```md
| [Snake](https://corykacal.github.io/All-Potential-Puzzles/#snake) | Turn the chain where two cubes meet until the brick becomes the picture. Pick one of 23 pictures or draw your own with 18 squares. |
| Snake, dead ends folding blind, heart, seed 42 | 679 | 2,545 | 4,839 | 11,785 |
```

`guides/kits.md`:

```md
| [Snake](https://corykacal.github.io/All-Potential-Puzzles/#snake) | Start from the solid brick, 4 × 3 × 3 cubes, or from a loose snake. The goal picture belongs on the sheet. | Each picture needs its own threading order. Keep the cubes at the same cube size, clearance and cord. A new snake may need a few more straight or corner cubes. The tray fits one picture. |
```

## Checked by computer

Fold and dead end counts of every chain by a second search that shares no code with the site. The walkthroughs of all 82 chains, sampled at 12 moments in each step, in millimetres (`--all`, several minutes; the default run takes one chain per picture): rigid cubes, no collisions, straight cord, at most one joint pulled by one cube, turn directions as worded. Closed solids, unique names, plates within 220 mm. Verdicts, search, Stop, saving and opening in a real browser, as a file, at 1440 and 390 pixels.

The checker in `lab/engine/` passes on the patched site (`node lab/engine/check.js snake`): all shapes print without supports, every move of the route runs free in both directions, and turns that should jam do, also with the gap at 0.1 and 0.3 mm per side. It was run on heart chains at two levels, and without the gap changes on giraffe and chair. It does not test threading. `../../shape-snake/parts_check.py` covers the bores and knots.

## Not checked

Nothing has been printed. Cord tension, knots, how the joints feel, the gap of 0.1 mm per side and whether 24 or so steps can be followed by hand need a real snake. There is no play mode. The level is a count of dead ends, not a test with people.

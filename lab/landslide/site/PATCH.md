# Add Landslide to the Workshop

```sh
node lab/landslide/site/install.js docs
```

Run it from the repository root. It copies six files into `docs/` and adds the lines below to shared files. A second run changes nothing. If it can't find a line it looks for, it stops with the file name before it writes anything. Then make the edits by hand.

## New files in docs/

| File | What it does | Comes from |
| --- | --- | --- |
| `landslide-rules.js` | Rules and solver | `lab/landslide/rules.js` |
| `landslide-mesh.js` | Tray, cup, bars, coin and lid as solids | `lab/landslide/landslide-mesh.js` |
| `landslide.js` | The printed parts as a family | `lab/landslide/landslide.js`, with one `require` changed for the new name |
| `landslide-page.js` | Boards, reset, sliding, pictures, texts | here |
| `landslide-play.js` | Dragging, keys, buttons, phone | here |
| `landslide-page.css` | The tipping pad and the sheet | here |

## Lines added to shared files

| File | Where | What |
| --- | --- | --- |
| `index.html` | after `play.css` | link to `landslide-page.css` |
| `index.html` | after `stopper.js` | four scripts, in this order: rules, mesh, landslide, page |
| `index.html` | after `quilt-play.js` | `landslide-play.js` |
| `index.html` | before `#quiltPanel` | the panel, `#landslidePanel` |
| `workshop.js` | after `new QuiltPlay` | `new LandslidePlay(player,viewer)` |
| `workshop.js` | `render`, after the `tiltPlay.render` line | draw the tray, then stop when it is in use |
| `motion.js` | `pose`, before Dials | use the family's own motion |
| `diagrams.js` | `PuzzleDiagrams` | the four pictures |
| `challenge-pdf.js` | before the Blackout check | refuse a sheet without both pictures |

The notes, steps, info line and menu entry come from `engine.page` and need no edit.

## Unfinished

UNFINISHED

## Check

```sh
node lab/landslide/site/test_landslide_site.js
```

The test works on a temporary copy of `docs/` and removes it. It covers the installer, 200 random tips on two boards against a second version of the rule, all 40 boards with solution and reset, play in a stand-in page, and the PDF sheet.

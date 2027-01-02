# Put Drawers on the website

The page lets a visitor pull the rings and drawers of the chest by hand. Moves come from
[rules.js](../rules.js), solids and print files from [drawers-parts.js](../drawers-parts.js),
locks from [kits-drawers.json](../kits-drawers.json).

## Install

```
node lab/flush-drawers/site/install.js docs
node lab/flush-drawers/site/install.js docs --tests .
```

The second form also adds the line for Drawers to `test_play_steps.js`. The script looks up
every place before it writes. If a line it needs has changed, it stops and names it. A second
run changes nothing, and it can run before or after the installers of other puzzles.

## What it adds

| File in `docs/` | Change |
| --- | --- |
| `crossed-rules.js`, `crossed-window.js`, `drawers-parts.js` | Copies of `rules.js`, `window.js` and `drawers-parts.js` |
| `drawers-kits.js` | Made from `kits-drawers.json` |
| `drawers.js`, `drawers-play.js`, `drawers.css`, `icons/drawers.png` | Copies from this folder |
| `index.html` | One style sheet after `rig-play.css`, five scripts after `keybunch.js`, one after `rig-play.js` |
| `workshop.js` | One line after `const rigPlay=…`, and the line `const playingRig=…` becomes two |
| `workshop.css` | The icon, after Key Bunch |

Run the script again after a change to the rules, the kits or the parts.
Print export, the challenge PDF, the pictures in How to play and its one-page handout
come from the shared code. They need no edit.

## Unfinished

- The icon, the test for this folder, and a look at the page on a phone width and at the
  printed How to play page. Next step: write `test_drawers_site.js`.
- Nobody has printed the chest yet.

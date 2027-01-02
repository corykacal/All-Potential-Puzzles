# Stopper and Key Bunch: update for the page

Both puzzles, rig-play.js and build.js are already on main. This is an update, made on main as listed in baseline.tsv.

    git apply --check changes.patch && git apply changes.patch

`docs/` and `test_rig_play.js` hold whole files for reading. The patch already contains them. rig-play and build.js did not change.

## What changes
- Stopper: one box serves every puzzle. A new puzzle needs only a new green block. White rim, shorter labels.
- Key Bunch: new key shapes, colours and ring, clearer texts.
- Both: new icons, and one friction line under Printing & assembly and in the saved guide.
- `guides.js`: three lines that add `page.friction` when an engine has it. Other puzzles stay the same.
- `workshop.css`: one rule, a light edge round the icon of the chosen row, for every puzzle. Dark icons were lost there.
- Tests: two lines in test_play_steps.js, one key name in test_print_fit.js, more in test_rig_play.js.

## Take care
The puzzle files differ from the lab copies in the solid.js path, worker lines, shorter steps and the friction field.
Do not copy the lab files over them.

## Checked
All three tests pass. In Chromium at 1300 and 390 px, seed 42: every level, hints to a win, undo, STL, PDF and guide,
no console errors, no sideways scroll. Six seeds fit a 220 mm plate at every level.
Nothing has been test printed.

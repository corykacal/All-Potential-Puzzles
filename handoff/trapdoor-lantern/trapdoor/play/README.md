# Trapdoor on screen
- `index.html`: the playable page, one file, no network.
- `swap.js`: run `node swap.js` after ../logic/trapdoor.js changes. It replaces the generator block.
- `test.js`: run `node test.js` for the headless Chrome check. Pictures go to `shots/`.

Checked by script: solver routes played by mouse, touch and keyboard; exact wall stops; undo, restart, reload, sandboxed frame, 360 px, no console errors.
Differs from the version 1 CAD: wider window, slim bar and open collar so the jaws show, coloured lower plates, 2 mm less frame.
Not tried yet: a first-time player. The drawing does not match the version 2 parts in every detail.
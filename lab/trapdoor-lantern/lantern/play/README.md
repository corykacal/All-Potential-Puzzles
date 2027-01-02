# Playable Gemfall
Works: `index.html` (1.97 MB, self-contained, 16 puzzles). Rebuild with `node build_page.js`; add `--cad` after CAD changes (meshes are cached in `meshes.json`).
Layouts: `../final/logic/layouts/*.json` when present, per level.
Checked: `node test_page.js [outdir]` passes (headless Chrome, software WebGL). Six puzzles were played to a win in the page; the other ten are only proved solvable by search.
Real CAD meshes: base, roof, ring, core, hub and basket, bar body. Drawn from the layout: wheel floors and teeth, using the CAD dimensions.
Not tried yet: a real phone, a real GPU, a first-time player.
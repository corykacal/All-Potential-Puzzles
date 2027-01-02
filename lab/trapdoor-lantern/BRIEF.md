# Shared brief: Trapdoor and Lantern

Goal: two physical, 3D-printable puzzles, each a *procedural generator* (seed + difficulty -> rules, solver, printable parts).
Owner's bar: Rubik's-Cube-grade. Intuitive at face value, good UX, "dont make really bad puzzles that dont make sense". Novel is nice, good matters more.
Theory: repo_ref/research/universal/crossbar.md (any pairwise rule table = crossed sliders; rules interact) and crossbar_retract.md (continuous play collapses to the grid when contact width is between 1/2 and 1 pitch).
Repo rules to obey: repo_ref/AGENTS.md, repo_ref/docs/AGENTS.md, repo_ref/guides/workshop_style.md. Key ones: understandable with no manual, in one colour; start and win recoverable from the parts alone ("drop test"); no text on play surfaces; deterministic seed; minimum claims proved by complete BFS; report computer-checked vs needs-a-print separately.

## Trapdoor
Marble sits in a well over a closed trapdoor. Upper deck: plates h0 (north) and h1 (south), slide east-west. Lower deck: v0 (west), v1 (east), slide north-south.
Each h plate has a through-slot MAZE in each of its two quadrants. Each v plate has a round PIN in each of its two quadrants, poking up through the h plate's maze. So 4 visible mazes, 4 pins, 4 handles; every handle moves two pins (v handle: both its pins; h handle: both its mazes).
Each plate has a half-moon bite at the centre seam; only when all four are at HOME do the bites line up into a round hole through both decks and the marble drops.
Layout JSON (x east, y south):
{"n":5,"pitch_units":true,"start":[h0,h1,v0,v1],"home":[h0,h1,v0,v1],
 "mazes":{"h0v0":{"edges":[[[c,r],[c2,r2]],...]}, "h0v1":..., "h1v0":..., "h1v1":...}}
Plate positions are 0..n-1, increasing east (h) or south (v). Pin cell in maze h_i/v_j is c = n-1-h_i, r = v_j in the plate's own frame (c increases east, r south). A move along a slide is legal iff BOTH mazes on that plate have that edge open. Cells touching no open edge are solid.

## Lantern
Wheels stacked on a core, each free to spin unless blocked; vertical bars around them, each free to slide unless blocked. Wheel i x bar j is a crossing: same theorem on a cylinder.

## Working rules for agents
- 4 CPU cores are shared by everyone: keep scripts small, no run over ~5 min, at most 1 process at a time each.
- Work only in your assigned folder. Plain JS (Node 22, no build step) for generators and geometry, style like repo_ref/docs/*.js; `manifold-3d` npm is installed in /home/user/work (CSG). Python with numpy/scipy/trimesh/shapely/manifold3d/matplotlib/PIL is available for independent checks. google-chrome is present (headless) and three.js is in node_modules for renders.
- FDM printing: 220x220 bed, 0.4 nozzle, no supports wanted, sliding clearance 0.3-0.4 mm per side, min wall 1.2 mm.
- Be honest: if the thing is poor, say so with evidence. Do not spawn further agents. Do not touch network services or the user's device.
- Final message: under 350 words: what exists (paths), measured facts, weaknesses, what you recommend.

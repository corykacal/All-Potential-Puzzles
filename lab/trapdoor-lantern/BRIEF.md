# Design notes: Trapdoor and Lantern

Each puzzle is a generator: a seed and a level give the rules, a solver and printable parts.
Theory: `research/universal/crossbar.md` (any table of pairwise rules can be built from crossed sliders) and `research/universal/crossbar_retract.md` (loose play collapses to the grid when the contact width is between 1/2 and 1 pitch). `trapdoor/theory/edge_retract.md` extends the second to round pins, and to a marble that falls.

## Trapdoor
A marble sits in a well over a closed trapdoor. Plates h0 (north) and h1 (south) slide east-west. Plates v0 (west) and v1 (east) slide north-south.
Each h plate has a maze slot in both of its quadrants. Each v plate has a round pin in both of its quadrants, standing in the h plate's maze. So there are 4 visible mazes, 4 pins and 4 handles, and every handle moves two crossings.
Each plate has a half-moon bite at the centre. Only when all four are home do the bites line up into a round hole, and the marble drops.

Layout JSON (x east, y south):
```
{"n":4,"start":[h0,h1,v0,v1],"home":[h0,h1,v0,v1],
 "mazes":{"h0v0":{"edges":[[[c,r],[c2,r2]],...]}, "h0v1":..., "h1v0":..., "h1v1":...}}
```
Plate positions run from 0 to n-1, increasing east (h) or south (v). The pin cell in maze h_i/v_j is c = n-1-h_i, r = v_j in the plate's own frame. A slide is legal only if both mazes on that plate have that edge open. Cells with no open edge are solid.

Rules the design follows:
1. Every wall contact should carry at least 25 N in PLA.
2. Swapped plates must give the same puzzle or not fit.
3. A knob, its plate and its two pins must read as one piece. Home is a round pocket the shape of the pin. The jaws under the marble stay visible.
4. The marble is 16 mm steel or glass, held until all plates are within about 1 mm of home.

## Lantern (Gemfall)
Four wheels turn on a core in six steps. Three toothed bars slide up and down around them in three steps. A tooth stops a wheel where it meets a raised part of the rim, so each wheel and bar is one crossing. A marble rests in a pocket of the top wheel. When that pocket is over the hole of the next wheel, it falls one floor. It wins by rolling out of the door in the base.

## Printing
One nozzle of 0.4 mm, a 220 mm bed, no supports, sliding gaps of 0.3 to 0.4 mm per side, walls of at least 1.2 mm.

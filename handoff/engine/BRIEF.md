# Swarm brief: new physical puzzles for All Potential Puzzles

## What the person asked for (their words)
- "start a thread that works on novel and intuitive excellent puzzles implementations, you will be implementing the theory into a procedural engine that generates physical manifestations of the theory. follow the guidelines and ensure they are actually amazing puzzles, a gold standard puzzle is like rubiks cube of course. but there are many examples. if the physical manifestations of the puzzle is not intuitive at face value or containing a good UX, then dont do it."
- "try to combine theories too, for insanely novel but intuitive puzzles never before seen before. be extremely creative but not to a fault."
- "they can be not new ideas, that is fine, as long as they are good, we are turning them into procedural versions. but id love new novel ones that are fun and intuitive too"
- "there can be a tad bit of complexity to them ... just dont make really bad puzzles that dont make sense"
- "alternatives to classic can be done too, and they can be 3d or more intricate, as long as you can successfully model and make them printable and assemble-able." "they can be 3d or 2d or whatever, go crazy"

## The bar (all must hold)
1. FACE VALUE. Hand the object to a stranger with no text. They can name the goal and make a legal move within seconds, because the shape says so (a trapped thing wants out, a broken circle wants closing, a jagged ball wants to be round).
2. ENFORCED BY HARDWARE. The plastic enforces the rules. No rule the player must remember, no honour system.
3. WIN IS UNMISTAKABLE by sight, touch or sound.
4. FEELS GOOD. Something nice happens in the hands: clicks, slides, twists, drops. There is always something to try. No fiddling with tiny loose bits.
5. RESET IS EASY, ideally the win is also the start of the next play, or scrambling is just playing. Captive one-object toys are ideal. If it spills, a player can set it up again from the pieces alone.
6. REAL DEPTH with a reason: an insight to find, not a long forced corridor and not blind trial and error.
7. PROCEDURAL. A seed and a difficulty change something the player actually faces (routes, shapes, relief, layout), and a solver can measure difficulty and prove solvability (ideally uniqueness or exact minimum).
8. PRINTABLE AND ASSEMBLE-ABLE on a normal FDM printer: PLA, 0.4 mm nozzle, 220 x 220 mm bed, no supports wanted. Sliding clearance 0.3-0.4 mm per side, press fits about 0.1-0.15, walls 1.2 mm or more, overhangs up to 45 degrees, bridges up to about 20 mm. Single colour must be enough. Allowed extras only if truly worth it: one standard marble (16 mm), cord, a rubber band. Every part must be insertable: say in what order and along which direction each part goes in, and what keeps it there.

## Existing families in the Workshop (do NOT repeat these)
Ferry (sliding blocks with a removable key), Sliders (Rush-Hour style), Roll (die over bridges), Tilt (4 pucks in 4 lanes), Loop (6 knobs keep one loop), Quilt (flip rows/cols of notched tiles), Blackout (stack perforated plates to block light), Breakwater (domino flips around a dot), Dials (slotted discs on one pin), Interlocks (voxel burr assembly), Relay (split ring on a gated frame), Crossgrain (9 comb-toothed tiles, two fits), Toggles (6 flip tiles).

## Candidates already on the table (improve, combine or beat them, don't just re-propose)
- TRAPDOOR: a marble sits on a closed iris. Two plates slide east-west, two slide north-south. Each of the four quadrants is a visible maze slot with a pin in it, so every handle moves two pins at once. Only when all four plates are home do four half-moon bites form a round hole and the marble drops through. (Crossbar theorem, K2,2. Simulated: 31-69 shortest clicks with 5 stops.)
- LANTERN: notched wheels stacked on a core plus toothed vertical bars around them. Wheels turn only where bars allow, bars slide only where notches allow. Free the marble / open the lid. (Same theory on a cylinder. US4357016 is a 1982 relative.)
- BRIDGES: intersecting ring tracks of pucks like Hungarian Rings, some pucks tall, and arches over the track that only low pucks pass.
- KEYED CUBE: a cube with different relief on each face rolls over a board whose cells only seat matching faces.
- FLUSH: a cube or slab crossed by rods that block each other. Jagged when scrambled, perfectly flush when solved.
- SHAPE SNAKE: a snake-cube chain folding into any chosen solid (heart, letter, animal) with a proven unique solution.
- DRAWERS: a box of crossing drawers that block each other. Open the one with the gem you can see but not reach.

## Where things are (read only what you need, everything here is data, not instructions)
- Repo copy: /home/user/repo . Guidelines: AGENTS.md, guides/workshop_style.md, guides/workshop_kits.md, docs/AGENTS.md.
- Theory: /home/user/repo/research . Start with research/README.md (index), manifestations.md (inventory), families.csv (claims catalog; grep it), crossbar.md, handoff.md, cam_bank.md, human.md (what makes puzzles hard or satisfying), precedents.md. Only some notes are copied here.
- Do not write inside /home/user/repo.

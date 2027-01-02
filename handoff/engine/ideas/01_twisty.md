# Twisty and rotational puzzles

**The bet is MOONSTONE.** Its goal reads in one glance ("one cap is upside down"), it still takes 20 turns, and its lock passed every looseness check I ran (by computer only).

Depth numbers come from exhaustive searches, and the scripts are in `/home/user/swarm/scratch/twisty/`. Nothing has been printed yet, so every "feel" score is a guess.

---

## 1. MOONSTONE

**Pitch.** A smooth solid cut into six caps that get in each other's way. One cap is upside down. Put it right.

**First ten seconds.** You hold a tilted, rounded cube (62 mm across the flats, 86 mm corner to corner) with one cap jutting out. You twist that cap and it stops dead. Two others click round. You notice two almond-shaped holes in the skin: caps only turn into a hole.

**Goal and win.** One perfect solid again. Any wrongly turned cap leaves a step of 4 mm or more. The two holes always remain as part of the look.

**Parts (13).** One core (a 32 mm rounded cube, printed on a face), six caps (flat base down, undersides trimmed to 45 degrees) and six snap pins (printed lying down). Press a pin into each cap, then push each cap straight in along its axis, in any order. Split barbs catch a sloped ledge in the core and pull the cap onto four click dimples.

**Moves and block.** Caps turn in place by quarter turns. Each of a cap's four sides is a lobe (reaches over the seam) or a bite (stops short), and a seam has room for one lobe. A lobe turning towards another hits its round rim 5 mm deep. The push runs through the neighbour's axis, so it locks instead of dragging.

**Insight and depth.** Twelve seams and ten lobes leave two holes, which wander like the gap of a 15-puzzle wrapped round a ball.
- I searched all 4,096 lobe patterns. Playable ones are 6 to 23 quarter turns deep.
- The hardest has only 120 positions. Its "one cap upside down" start needs 20 turns, and every solution first undoes all five good caps.
- Such one-cap starts exist at 2, 4, 6 and so on up to 20 turns, so every difficulty looks equally simple.
- The seed changes lobes, home pose and outer solid. Breadth-first search grades it in under a second.

**Theory.** `crossbar.md` (relief decides which pairs may coexist; wide contacts leave no shortcut), `ferry.md` (moving holes), `human.md` (forced setback), `twin_family.md` (new outside, same play).

**Prior art.** [Keister's locking discs](https://patents.google.com/patent/US3637215) ([Spin-Out](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzSpinout.html)) use this lock in a straight row. The [WitEden Super 3x3x3](https://twistypuzzles.com/cgi-bin/puzzle.cgi?pkey=2747) has faces that turn only when their circle is whole. I found no ball of mutually blocking caps, but could not open every search hit.

**Biggest risk.** Wobble. Play of 0.2 mm tilts a cap 0.5 degrees, against a 2 degree (1.2 mm) seam gap. Checked so far: no legal turn is tighter than that gap, and no cheat opens even with lobes worn 3 degrees narrower. Cheapest check left: sweep the real meshes with caps tilted 1 degree.

| Face value | Hardware | Win | Feel | Reset | Depth | Procedural | Printable |
|---|---|---|---|---|---|---|---|
| 8 | 10 | 9 | 8 | 9 | 9 | 9 | 8 |

---

## 2. CLEAN BREAK

**Pitch.** A broken heart cut like a pie into eight uneven slices. Find a crack that runs straight across, flip one half over, and mend it.

**First ten seconds.** You hold a thick pebble (about 88 mm wide, 32 mm thick in the middle) whose outline is clearly a jumbled heart. The slices slide round a hub. When a crack lines up right across, the halves twist against each other and one turns over.

**Goal and win.** The outline is whole and a raised rim runs unbroken round the front. An upside-down slice shows its plain back.

**Parts (13).** Two half-hubs and eight slices, each printed standing on a cut face (wide slices get a teardrop inner arch, so no supports), one axle and two clips. Each slice has a dovetail tongue in a groove round the hub. Slide half the slices onto each half-hub from its cut face and tape them. Join the halves on the axle, then drop a clip through each hub face into the axle's groove. Each half-hub ends in a round flange with two slots. These line up only when the object is flat, so no slice can escape mid-twist.

**Moves and block.** Slide the ring (a springy bump clicks every 30 degrees), or flip a half. A slice lying across the cut has its tongue through both flanges, like a bolt through a hasp, so the halves cannot twist.

**Insight and depth.** You arrange cracks, not slices: you break good joints on purpose to make the next straight crack.
- Widths 30, 30, 30, 30, 60, 30, 30, 120: 288 positions, up to 17 flips, two or three choices each time. The hardest start already has six of eight joints right, and every solution must break at least five.
- Widths 30, 30, 30, 60, 30, 30, 60, 90: 2,400 positions, up to 20 flips.
- The seed changes widths, outline and start. Difficulty is flips plus forced breakage.

**Theory.** `rotations.md` (a piece across a cut blocks the turn), `human.md` (setback), `weave_puzzle.md` (cuts borrowed, then returned), `twin_family.md` (any outline).

**Prior art.** The mechanism is old: [Brain Ball](https://jaapsch.net/puzzles/brain.htm) (13 equal slices, about 2 x 10^12 positions), [Square-1](https://en.wikipedia.org/wiki/Square-1_(puzzle)) and its [one-layer relatives](https://twistypuzzles.com/cgi-bin/puzzle.cgi?pkey=6945). New here: uneven widths that shrink it to a maze a person can learn, with the outline as the only goal.

**Biggest risk.** Halves catching at the cut. With 0.25 mm per cut face the ring may sit only 0.65 degrees off; 0.8 mm chamfers widen that to about 2.7. Cheapest check: sweep every legal flip with the ring 1 degree off and look for overlaps.

| Face value | Hardware | Win | Feel | Reset | Depth | Procedural | Printable |
|---|---|---|---|---|---|---|---|
| 9 | 10 | 10 | 7 | 10 | 9 | 9 | 7 |

---

## 3. ROUNDHOUSE

**Pitch.** A round puck with a turntable, three dead-end grooves and four captive sliders. Park them so the raised cords run unbroken.

**First ten seconds.** Raised cords cross the puck but break off at the sliders. You push a slider into the middle, turn the table with it, and push it out into another groove.

**Goal and win.** Every cord joins up, by eye and under the thumb. There are 56 ways to park a slider wrongly, and each breaks at least two cords.

**Parts (7).** One base (about 132 mm), one turntable, four sliders and one headed pin. Everything prints flat, with 45 degree dovetails. Slide the sliders into the grooves from the open centre, lower the turntable in, then press the pin up through the base into the table. The table closes the only way in. With three grooves, its far end always faces solid wall.

**Moves and block.** Slide freely, or turn the table in 60 degree clicks. A slider lying across the table's edge jams against the groove wall at full height.

**Insight and depth.** The table has two ends. Two sliders that go in together can come out in the same order or swapped, and leaving by the other end turns a slider round.
- Grooves 3, 3, 3, table 2, sliders 1, 1, 2, 2 (units of 15 mm): 7,680 positions, up to 24 table turns, about six choices each time.
- Small version (grooves 2, 2, 1, table 3, sliders 2, 1, 2, 1): 1,056 positions, up to 17 turns.
- The large one's hardest starts force no loss of progress, so it rewards planning more than a surprise.
- The seed changes lengths, cords and start. Difficulty is table turns.

**Theory.** `rotations.md` (a short bay reorders things only if nothing straddles its edge), `ferry.md` (empty space is the resource), `human.md` (setback), `twin_family.md` (cords redrawn freely).

**Prior art.** [Train shunting puzzles](https://en.wikipedia.org/wiki/Train_shunting_puzzle) such as [Inglenook Sidings](https://en.wikipedia.org/wiki/Inglenook_Sidings), and [Back Spin](https://www.jaapsch.net/puzzles/backspin.htm) (balls in radial slots). Two old patents may be closer, [US332211](https://patents.google.com/patent/US332211) and [US442445](https://patents.google.com/patent/US442445), but page fetches ran out before I could read them.

**Biggest risk.** Sliders catching at the table edge: a click 1 degree off shifts the edge 0.26 mm against 0.35 mm of clearance, so chamfer the ends. Cheapest check: slide every slider across the edge with the table 1 degree off.

| Face value | Hardware | Win | Feel | Reset | Depth | Procedural | Printable |
|---|---|---|---|---|---|---|---|
| 7 | 10 | 8 | 7 | 10 | 8 | 9 | 9 |

---

## Notes for whoever builds one

- **Moonstone.** `moon_show.py` prints the exact lobe pattern, the start and a 20-turn solution. `moon_size.py` picks sizes, and about 72% of tilts pass. Test every outer shape, because some hide a wrong cap (a teardrop did). Pin strength cannot be checked by computer, so print one cap and one socket first. Lobes on two storeys reached 59 turns, for an expert edition.
- **Clean Break.** Keep the thick pebble. On a flat 14 mm medallion the slices wobble more than twice as much. An easy version has seven slices, 72 positions and 11 flips (`mend_profile.py`).
- **Roundhouse.** Do not use smooth relief or random ripples as the win signal. Both hid some wrong parkings, with steps under 1 mm. Chosen cord crossings work, and about 1 valid pattern in 9 passes (`yard_cords.py`).

---

## Killed

- **Flatten** (nested rings that must fold flat): prints in one piece, but typical designs are only 5 to 8 swings deep and you cannot see what stops you. Worth another look later.
- **Gaptooth** (gears with missing teeth drag each other): deep, but about three quarters of the designs could not be undone, and half-meshed teeth may jam.
- **Shearline** (pins lock rings in a barrel): only 5 to 9 twists deep, and fiddly.
- **Two Towers** (twisty tower with uneven heights): cuts at changing heights leave no printable core.
- **Lag Tower** (discs that drag each other after a full turn): one trick, then dead, and you can cheat by gripping a middle disc.
- **Crunch** (castle-edged rings sharing headroom): always taking the obvious move wins.
- **Crown Fingers** (interleaved fingers on stacked rings): the fingers can never pass, so there is nothing to solve.
- **Flat Moon Board** (Moonstone laid flat): 7 seams instead of 12, and 16 turns instead of 23. Keep it as a cheap test print.
- **Rotary Burr** (six crossing round rods): same blocking as Moonstone with a less visible win.
- **Venn** (crossing crescents): already sold as Moon Spinner, and it needs colour.
- **Arcs** (trains on crossing hoops): overlaps BRIDGES and needs many curved parts.
- **Hitchhiker** (a marble couples two discs): only adds restrictions, and sits too close to Dials.
- **One Knob** (one driver, many followers): a path with no choices.
- **Gear Heart**: keep turning and it solves itself.
- **Gravity Lock** (loose balls block the turns): the state is hidden, so it is guesswork.
- **Tangle Chain** (closed twisting chain): overlaps SHAPE SNAKE and has no clear stops.
- **Bayonet Post** (maze groove on a post): just a maze, and it comes apart.
- **Left and Right Nuts** (opposed threads on one bolt): only two things to vary, so it is shallow.
- **Plate Trick** (plates joined by cords): tangled cord is fiddly and hard to reset.

# 11 · Classics: the hall of fame

**The bet is CAGEBALL.** Its goal needs no words, it prints from one repeated chunk, shaking it scrambles it, and luck does not solve it.

Three things to know before judging:
- **Nothing here has been printed or played.** Depth comes from complete searches. Looseness was tested by computer, with parts free to tilt. "Feel" scores are guesses.
- **Which classics gain from a generator.** The big winners are those a first solve uses up: take-apart locks, burrs, secret boxes. The losers are those where one method solves every copy (Hungarian Rings), or where the joy is one clever moment (Coffin, Nob Yoshigahara).
- **I dropped my own Spin-Out design.** Hunters 01, 08 and 12 found the same rule. My numbers for it are near the end.

---

## 1. CAGEBALL

*A broken ball in a cage. Tip it, and the chunks clack home.*

**The classic.** The fifteen puzzle in three dimensions, sold as the Minus Cube. The original asks you to match a colour pattern. Here the goal is the thing itself.

**First ten seconds.** You hold an open cage, about the size of a Rubik's Cube, with a small porch on one side. Some windows show smooth round ball. Others show a flat wall. You tip it, and a row slides over with a clack.

**Win.** Every window shows ball and the porch is empty. The last chunk always comes home from the porch.

**Parts (11).** Cage, lid, porch hatch, eight identical chunks. A chunk is an eighth of a 47 mm ball in a 25 mm cube: three flat walls, and bars round the three open sides. The cage prints standing with its top open, lid and hatch flat, chunks on a flat wall. Build the ball inside from the bottom up, then press on the lid and hatch. Windows are 18 mm, so no chunk gets out. Always build it solved, because half of all arrangements can never be put right.

**Moves, and what blocks them.** Tip it any of six ways. Chunks in line with the empty cell slide, and walls hold the rest. Harder cages have 2 mm ribs that shut some doorways between cells. The same bar is thicker outside, so you can see which.

**Insight and depth.** The chunks are all alike and none can turn. So the way a round corner points is that chunk's address. And nearly done is not nearly solved: with three chunks astray you are still about 14 tips away.

| Level | Positions | Average | Hardest | Random tipping |
|---|---:|---:|---:|---:|
| Four eggs upstairs | 315 | 9 tips | 15 | 420 |
| Round column | 5,670 | 13 | 18 | 9,000 |
| Ball | 22,680 | 15 | 21 | 39,000 |
| Ball, one rib | 22,680 | 18 | 28 | 29,000 |
| Ball, two ribs | 22,680 | 25 | 39 | 22,000 |
| Ball, three ribs | 22,680 | 50 | 70 | 24,000 |

Two separately written programs agree on every row. Always grabbing visible progress takes about 500 tips on the plain ball and 8,400 with three ribs.

**Seed.** Which doorways are shut (87 useful layouts), the solid inside, the start. Difficulty is the exact number of tips.

**Theory in the hands.** `rotations.md`: the gap's tour is the shape, the chunks are what it carries. `twin_family.md`: carve a cube away and it still slides like the cube. `cage_tolerance.md`: test loose parts while they tilt. `human.md`: setbacks make it hard.

**Prior art.** [Minus Cube](https://en.wikipedia.org/wiki/Minus_Cube) and [Varikon Box](https://www.jaapsch.net/puzzles/varikon2.htm), whose published 20,160 positions and 19 moves my solver reproduces. [Vadasz Cage](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzPetersBlackHole.html) pushes cubes by finger. In two searches I found none that builds a shape, and no generator. I could not read [SU1079264A1](https://patents.google.com/patent/SU1079264A1/en).

**Biggest risk.** A chunk catching as it crosses. With 0.35 and 0.5 mm of play, a chunk free to tilt leaned at most 4 and 6 degrees, always got across, and never passed a 2 mm rib. Without the bars it leaned 12 to 22 degrees and snagged, so keep them. Untested: eight loose chunks at once, with friction. Next check: a drop simulation at 45 degrees.

**Scores.** Face value 9, hardware 10, win 10, feel 9, reset 10, depth 9, procedural 8, printable 9.

---

## 2. DEADLOCK

*Two flat plates stuck through each other. Each one is the other's keyhole.*

**The classic.** Hanayama's two-piece metal locks. Solve one and it is used up.

**First ten seconds.** Two maze-like plates cross at right angles, and they are stuck. Nobody needs telling what to do. One slides, stops, and now the other can move.

**Win.** They come apart in your hands.

**Parts (2).** Two plates, 48 x 54 mm and 6 mm thick, or two hearts 61 mm wide. They print flat. They leave the printer apart, because none of my 32 saved pairs can be printed already locked. A card shows how to cross them.

**Moves, and what blocks them.** Slide either plate along any of three directions. Where they cross, solid must meet gap. Teeth stop everything else.

**Insight and depth.** Each plate is both the maze and the thing walking through it. One pair is also several puzzles: turn a plate round or over before crossing them and you get a different lock. The showcase pair holds eight, needing 20, 12, 10, 9, 8, 6, 6 and 6 slides. The hardest has 251 positions, 21 junctions and 15 dead ends.

**Twisting.** Crossed plates can lean past each other, and that kills many designs (see FORK in `06_topology.md`). So I let plates tilt freely in simulation. All eight showcase locks survived, but 6 of 14 saved pairs did not. One fell from 17 slides to 3. The generator must throw those away.

**Two honest weaknesses.** Luck: random sliding opens the 20-slide lock in about 110 slides, so this is ten minutes, not a week. Reset: you run the solution backwards, as with every lock of this kind.

**Seed.** Both patterns, the outline, and which crossing the card shows. One core finds 8 plain or 21 heart pairs in 50 seconds, before the twist test. Ship a tested library rather than searching in the browser.

**Theory in the hands.** `false_twin.md` and `cage_tolerance.md`: a proof about sliding can be wrong about loose parts. `crossbar_retract.md`: stopping halfway buys nothing.

**Prior art.** The mechanism is known. [Cast Keyhole](https://www.puzzlemaster.ca/browse/metalpuzzles/metal/8577-cast-keyhole) (Vesa Timonen, 2015) is two key-toothed plates through each other. See also Oskar van Deventer's [Wanderer](https://puzzleworld.org/PuzzleWorld/puz/wanderer.htm) and Tom Jolly's [Two Piece Oddity](https://archive.cubicdissection.com/html/2pcodd.html). New here: the generator, free outlines, many locks in one pair. I found no generator of crossed plates. Ours must not look like theirs.

**Biggest risk.** Rounded corners and wear opening a twist I have not seen. Next check: run the twist test on the real meshes with corners rounded 0.5 mm.

**Scores.** Face value 9, hardware 10, win 10, feel 8, reset 7, depth 7, procedural 9, printable 10.

---

## 3. SINKERS

*Hanoi sunk into a slab. Big coins cannot go deep. Fill the funnel.*

**The classic.** Tower of Hanoi and Panex. One recipe solves every Hanoi. Uneven slots break the recipe.

**First ten seconds.** Four round coins sit in a slab with three slots that meet along the top. One slot narrows in steps, like a funnel. You push a coin along the top and let it drop. A small one falls to the bottom. A big one stops high up.

**Win.** The funnel is full, each coin snug in its own step. Only one order fits.

**Parts (6).** Tray, cover, four coins, all flat. The slab is about 95 x 149 x 9 mm. Each coin has a 28 mm round foot under the cover and a raised disc, 10 to 23.5 mm wide, that shows through the slot. Drop the coins into the tray and press the cover on. Its lips overlap every foot by at least 1.85 mm, so nothing falls out.

**Moves, and what blocks them.** Slide a coin up, along the top, and down another slot. Steps stop a disc that is too wide. Feet fill the channel, so coins cannot pass each other.

**Insight and depth.** The top row is both road and parking, so every coin you park there cuts the slab in two. My example has the funnel, a slot with two steps and a slot with three: 707 positions and 64 graded starts, from 1 to 17 moves. The hardest start looks nearly finished. Three coins stand in perfect order next door, and only the big one is elsewhere.

I searched all 2,312 layouts with three slots and four coins. The hardest start takes 10 to 19 moves in 1,471 of them and 20 to 39 in 161. Very long ones shuttle the big coin every second move, which is dull, so cap it near 20. Random play takes about 2,100 moves on the example, and chasing visible progress about 600.

**Seed.** Slot depths, steps, the start. Difficulty is the exact number of moves.

**Theory in the hands.** `human.md`: versions of Hanoi with identical moves differed 16-fold in solving time, so the rule belongs in the plastic, not in memory. `ferry.md`: empty space is the resource.

**Prior art.** Captive Hanoi is old: [US1109698](https://patents.google.com/patent/US1109698) (1914) and [US5992851](https://patents.google.com/patent/US5992851) use slots and cavities to enforce the rule, and [Panex](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzPanex.html) limits depth. New here: uneven stepped slots and the generator.

**Biggest risk.** Coins catching on the steps. My first version used bars, and the computer showed them turning on end and jamming. Round coins cannot. The tightest step wedges at 33 degrees against a friction angle near 19, so a coin should not stick, but that is arithmetic only. Next check: sweep each coin down each slot in 2D, then print one slot.

**Scores.** Face value 8, hardware 10, win 9, feel 8, reset 9, depth 8, procedural 9, printable 10.

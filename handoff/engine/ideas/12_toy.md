# 12 · The toy designer's three

**What has been checked.** The depth figures come from small rule solvers, and each example design was solved by two separately written programs that agree. The overlapping-disc rule behind the first two was also tested on real 2D outlines with clearance and wobble. Nothing has been modelled in 3D, sliced or printed. Programs are in `/home/user/swarm/scratch/toy/`.

Moonlock and Elbow Room use the same locking wheel, so one generator can build both. All parts are meant to print without supports.

## 1. MOONLOCK (the one I would bet on)

**A round box whose lid is loose but will not come out, because six bitten discs lean over its edge.**

**First ten seconds.** They lift the knob. It rattles and stops under the rims of six moon-shaped discs, packed round it like petals. One moon clicks round under a thumb. The next will not budge.

**Goal and win.** Get the lid out. When all six bites face it they form one round hole, and it lifts out.

**Parts: 10, about 112 mm across.**
- Six moons, 40 mm wide, printed face down, shaft up.
- Top plate, printed face down, with a 10 mm deep well for the lid.
- Flat keyhole plate, with springy fingers that click on a six-sided neck on each shaft.
- Lid, printed skirt down. Box, printed open side up.

**Assembly.** Drop six shafts through the top plate. Slide the keyhole plate 5 mm sideways underneath to catch all six necks. Press this unit into the box, whose wall locks the plate. Put the lid in while the moons are open.

**Moves and blocking.** Turn one moon any number of 60-degree clicks. Moons are 20 mm in radius but stand 36.25 mm apart, so rims overlap by 3.75 mm. A bite is the neighbour's own circle cut from the rim. A moon turns only while both neighbours show it a bite. Otherwise rim hits rim. The lid's flange sits under the moons, and its skirt stops it tipping out past one of them.

**Insight and depth.** "It only turns when both neighbours look at it", so work back from the open flower. In a random sample 59% of bite sets were playable, and one in five needed 10 to 12 turns from its hardest start. The example takes 11, with 7,475 positions and about 12 choices at each. The 19-turn record has about 7, so it is closer to a corridor. The seed sets the bites, which are the visible shapes. Difficulty is shortest solution and choices per position.

**Theory.** `crossbar.md` (any table of forbidden pairs can be built), `cam_bank.md` (one condition of each pair stays true), `crossbar_retract.md` (half-positions open no new route), `human.md` (choice beats a forced path).

**Prior art.** The rule is William Keister's [locking disc puzzle](https://patents.google.com/patent/US3637215), sold as [SpinOut](https://jaapsch.net/puzzles/spinout.htm), where a row of discs frees a slide. [Printable copies](https://www.printables.com/model/183990-the-spinout-puzzle) exist. I add the closed ring, the seeded bites and the lid. Three searches found no ring version.

**Biggest risk.** A moon sits slightly off its click and a legal turn scrapes. I ran the cheap check, a 2D overlap sweep of bite patterns. At 0.5 mm clearance a moon can be about 2 degrees off before it rubs, and no half-turn or two-at-once trick appeared. Click strength needs a two-moon test print.

**Scores.** Face value 9, hardware 10, win 10, feel 8, reset 8, depth 9, procedural 9, printable 8.

## 2. ELBOW ROOM

**A caged marble is handed from wheel to wheel until it reaches the way out.**

**First ten seconds.** They see a marble inside a chunky wheel, and a gap in the wall beside the next one. They twist. The wheel clicks round, or jams on its neighbour. They tilt, and the marble rolls to the wheel's mouth.

**Goal and win.** Get the marble out. It rolls through the gap into the palm. To reset, roll it back in and take it home, since every move reverses.

**Parts: 8 plus one 16 mm marble, about 165 x 107 x 32 mm.**
- Five wheels, 56 mm wide, 21 mm tall. Each has one mouth from centre to rim, bites round the rim, and a roof with a 12 mm slot, so the marble shows but cannot be lifted out. Printed roof down. The floor is then a 17 mm bridge with the shaft on top.
- Tray with a low wall and two gaps, flat keyhole plate, flat bottom cover.

**Assembly.** As Moonlock: shafts down through the tray, keyhole plate sideways under them, then the cover to stop it sliding back. The marble goes in through a gap.

**Moves and blocking.** Turn one wheel, or tip the marble across where two mouths meet. Wheels overlap by 5.25 mm, so one turns only if every neighbour shows it a bite or its mouth. A marble halfway across jams both wheels until it rolls on. The wall closes every other mouth.

**Insight and depth.** In the example the marble starts right beside the exit wheel, yet must travel round through all five. You learn to move the empty wheels first. There is exactly one shortest solution: 14 moves with four hand-offs. Without the locking it takes 4. There are 2,940 positions, about 8 choices at each. A six-wheel example takes 15 against 6. The seed sets bites, gaps and cluster shape. Difficulty is shortest solution, moves added by the locks, and hand-offs.

**Theory, two ideas combined.** `crossbar.md` gives the locks. `rotations.md` gives the cargo: a body lying across a cut blocks the turn. `handoff.md` gives the test: remove one half and see what the combination adds.

**Prior art.** Keister's lock again. Rotating-disc mazes exist, such as [US 4,754,972](https://patents.google.com/patent/US4754972) and [US 5,292,126](https://image-ppubs.uspto.gov/dirsearch-public/print/downloadPdf/5292126), seen by title only. Three searches found no marble passed between locking discs.

**Biggest risk.** The marble is in a mouth as a neighbour's rim swings in, and it pinches. A 0.6 mm trough in the floor should keep it central until the toy is tipped about 22 degrees. Cheapest check: a 2D sweep of rim against marble for contact angles where friction would lock it. Then print one wheel to test the bridge.

**Scores.** Face value 9, hardware 10, win 10, feel 9, reset 8, depth 9, procedural 9, printable 7.

## 3. EGG

**A smooth egg that one flip turns jagged, and that has to be made whole again.**

**First ten seconds.** They twist the pointed half, then the blunt half. Where the cut runs straight through, one side flips over, and both ends of the egg turn jagged.

**Goal and win.** Make it smooth: all pointed slices at one end, all blunt slices at the other. A thumb can tell.

**Parts: 10 to 12, about 62 mm wide and 83 mm tall.**
- Two half-cores: half of a 10 mm band with a dovetail rail above and below, printed on the flat cut face.
- Seven to nine grooved slices, printed standing on their flat bases.
- One 8 mm axle, printed lying down.

**Assembly.** Slide the slices onto each half-core's rails from the open ends at the cut. Push the halves together on the axle, which is fixed in one and snaps into the other. Each half then closes the other's rail ends, so nothing can leave.

**Moves and blocking.** Twist the top, twist the bottom, or flip one side half a turn. Slices differ in width. One lying across the cut is a solid bar joining both sides, so the flip will not start.

**Insight and depth.** You have to build the straight cut before you can use it. Flips are legal in only 10 to 19% of positions.

| Slice widths, pointed / blunt | Positions | Hardest start | Shortest solutions |
|---|---|---|---|
| 60 60 120 120 / 60 60 120 120 | 1,080 | 7 turns | 8 |
| 60 60 60 180 / 60 60 120 120 | 2,520 | 11 turns | 8 |
| 45 45 45 45 180 / 45 90 90 135 | 12,800 | 19 turns | 4 |

The seed picks widths, scramble and outline (egg, pear, or a lopsided pebble where every slice has one home). 45-degree steps allow 80 width sets on the same half-cores. Difficulty is shortest solution and number of shortest solutions.

**Theory.** `rotations.md` (a rigid bond across a cut blocks the move that would split it) and `partial_actions.md` (moves legal only from some positions).

**Prior art.** [Square-1](https://www.speedsolving.com/wiki/index.php/Square-1) has the same twist, twist, flip logic. [Puck](https://jaapsch.net/puzzles/puck.htm) and [Rubik's Cheese](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzRubikCheese.html) are relatives. [Junior Morphegg](https://www.printables.com/model/172153-junior-morphegg-puzzle) is a printed egg on a bought 2x2x2 cube. [Sun and Zheng](https://www.cs.columbia.edu/~cxz/publications/twisty.pdf) generate twisty joints for any shape. I could not confirm how the [Ghost Square Golden Egg](https://speedcubeshop.com/products/ghost-square-golden-egg-ji-mod) works. The family is known. I add seeded widths and a printed core.

**Biggest risk.** Loose slices catch during the flip. By lever arm, 0.3 mm of play at a rail 19 mm out lifts the rim about 0.5 mm, against 1.5 mm for a hook near the centre. Cheapest check: sweep one flip with every slice at its worst tilt and look for collisions.

**Scores.** Face value 10, hardware 10, win 10, feel 8, reset 10, depth 9, procedural 7, printable 6.

## Killed, and why

- **Tumbler** (runner-up), a lock picked by dropping a marble through flipping leaves: the best sound and feel of all, but only the number of drops per slot matters, so seven leaves come down to two small numbers, and a hard shake opens it about once in 64 tries.
- **Ball-sort barrel** (one-pocket cap, flip and twist): sturdy and captive, but the seed changes only the scramble and "sort them" is a weaker goal.
- **Marble riding wheels to a central drop**: up to 29 moves deep, but Elbow Room does the same job with a clearer exit.
- **Jackpot cup** (plinko board with memory): usually 2 to 4 drops, and the deep cases are plain counters.
- **Self-resetting domino run**: almost no layout topples completely without sharp turns, and it needs 27 or more parts.
- **Hourglass barrel** (twist, flip, one marble): every joint solves on its own, and holding it level cheats gravity.
- **Twisted tower with one knob**: one trick solves every seed.
- **Petals that pivot shut into a coin**: long petals jam on each other's pivots and short ones hardly interact. Moonlock does this cleanly.
- **Bloom**, a 3D flower with notched hinges: the same rule as Moonlock with notches only about 0.4 mm deep.
- **Birdcage of turning bars**: the bars are either frozen or trivially open.
- **Petal wheels** (overlapping discs that swap petals): close to known twisty puzzles, with many parts and a goal that rests on texture.
- **Ring on a carved column with three pins**: collapses into one maze you wiggle through blind.
- **Plate that balances only when solved**: lovely idea, fuzzy win.
- **Lotus of nesting bowls**: Blackout again, with loose parts.
- **Push one button, another pops**: the press order is only a sort, and it needs springs.
- **Columbus egg that stands when solved**: depends on infill, and a marble shifts the balance too little.
- **Gear flower with carries**: every petal can be zeroed directly.
- **Puzzle-ring bangle**: pretty, but I found no clean way to solve or grade it.
- **Vine tower** (Missing Link style): well known, with 16 to 24 small tiles.
- **Ouroboros of turning beads** (TopSpin style): well known, and the seed changes only the scramble.
- **Snake in a burrow**: too few real decisions.
- **Squeeze maze with doors**: just a maze.
- **Shadow sculpture**: each layer solves alone.
- **Peg-and-cord picture hanging**: the goal needs text.
- **Tilt-cage marble maze**: partial tilts get round the rules.

## Numbers for whoever builds these

- **Moonlock example.** Bites `100010 101011 110010 110010 100101 100110`. Moon *i* sits at 60*i* degrees from the lid. Each string lists six rim positions in turn, 1 meaning bite. From moon *i* the lid lies at direction *i*+3, the next moon at *i*+2 and the previous one at *i*+4. `moons/ring show <six strings>` prints a full solution. A 12-turn set is `011001 000110 010111 010001 001011 011010`.
- **Elbow Room example.** Wheels 0 to 4 at lattice points (0,0) (1,0) (0,1) (-1,1) (1,1), with directions 0 to 5 as (1,0) (0,1) (-1,1) (-1,0) (0,-1) (1,-1). Bites `101100 101110 111000 101010 110110`, first digit the mouth. Start turned 0 5 2 1 2. The marble enters wheel 4 from direction 2 and leaves wheel 1 in direction 0. `moons/elbow_check.py` prints the solution and the six-wheel example.
- **Bite clearance.** Use 0.5 mm at 20 mm radius and 0.8 mm at 28 mm. Both gave about 2 degrees of click tolerance at true centres. Round the horn tips by about 1 mm.
- **Why pairs are enough.** In every collision-free pose tested, at least one disc of a pair was within 30 degrees of showing its bite. Rounding each disc to its nearest click is then always a legal position, so no combined motion beats the one-at-a-time rule. Tested on a 2-degree grid for patterns with one to four bites (`moons/lemma.py`, `moons/lemma_mouth.py`).
- **Lid skirt.** At 33 mm wide and 10 mm deep it cannot tip out with 0.4 mm clearance per side. At 8 mm deep the margin is thin.

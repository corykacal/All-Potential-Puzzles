# 08 · Shapes you can see wanting to be finished

**The bet is DOME.** Seven jagged posts want to be one smooth dome. The goal needs no words, and in 2D outline checks the lock still held with neighbouring posts 1 mm too far apart.

**What has been checked.** Depth figures come from complete searches of every position. I also tested the locks on 2D outlines with real clearances and half-turned parts. There is no 3D model, slice or print yet, so the "feel" scores are guesses. Rough pictures of all three are listed under "For whoever builds these".

**One rule runs all three.** A part turns in place only if its corners have room to swing past its neighbours. A sharp corner needs an opening. A rounded corner always passes. One solver and one outline checker can therefore serve all three.

**Overlap with other hunters.** The rule descends from William Keister's [locking discs](https://patents.google.com/patent/US3637215), sold as [Spin-Out](https://jaapsch.net/puzzles/spinout.htm). Hunters 01 (Moonstone) and 12 (Moonlock, Elbow Room) arrived at the same lock. Moonstone and my Ribbon Cube are close cousins, so build one of those two, not both.

---

## 1. DOME (the one I would bet on)

**Pitch.** Seven chunky posts with slanted tops. Turn them until they make one smooth dome.

**First ten seconds.** A stranger sees a jagged cluster of posts, about 128 mm wide. They twist one. It clicks round a sixth of a turn, or stops against its neighbour.

**Goal and win.** A dome you can stroke with your palm. Turn the six outer posts half way round and it opens into a flower. That is a second goal, so each win starts the next play.

**Parts (15).**
- A flat 5 mm base with seven holes and seven springy tongues.
- Seven posts, 40 mm across, 20 to 47 mm tall, printed standing. The centre one stands 8 mm proud for grip.
- Seven snap pins, printed lying down.

**Assembly.** Stand the posts on the base in the dome pose, matching the dots underneath. Push the pins up from below in any order. Barbs open inside each post, and the pin head holds from underneath. The tongues click into six grooves under each post.

**Moves and block.** Each post has sharp or rounded corners and flat or scooped sides. A sharp corner hits a neighbour's flat side after about 6 degrees. A scoop lets it through. All of it shows from above.

**Insight and depth.** The centre post never changes the picture, yet it runs the lock. Hold it still and only about 5% of positions, or fewer, can be solved.
- All 279,936 poses were searched. An easier seed averages 14 clicks to the dome (26 at most), a harder one 29 (46 at most). Dome to flower takes exactly 21 and 30.
- A simulated player who only makes moves that look like progress solves 0.5% and 0.1% of scrambles.
- The seed sets corners and scoops. Difficulty is the average number of clicks, and I hit targets from 6 to 50.

**Theory.** `crossbar.md` (relief can forbid any chosen pairs of positions), `crossbar_retract.md` (half-turns open no new route, confirmed here), `human.md` (27 to 41% of best-route steps do not look like progress).

**Prior art.** Keister's discs stand in a row and free a slide. [Turnstile](https://www.jaapsch.net/puzzles/turnstil.htm) has overlapping discs that swap pieces. I found no cluster of posts like this. [US4410179](https://patents.google.com/patent/US4410179A/enExample), "Shiftable element puzzle", would not open and should be read.

**Biggest risk.** The stop is only 1.9 mm deep. With posts 0.3 mm undersize and 1.0 mm further apart the rule still held. At 1.3 mm it failed. Cheapest next check: sweep the real meshes with posts tilted 1 degree. Fallbacks: 46 mm posts (2.4 mm stop) or nine square posts (about 5 mm).

| Face value | Hardware | Win | Feel | Reset | Depth | Procedural | Printable |
|---|---|---|---|---|---|---|---|
| 9 | 9 | 10 | 8 | 10 | 8 | 8 | 9 |

---

## 2. RIBBON CUBE

**Pitch.** A raised ribbon runs round a cube, but it is broken. Turn the six faces until it joins up.

**First ten seconds.** They hold a 62 mm cube. Each face carries a piece of ribbon whose ends point at nothing. They turn a face. It clicks a quarter turn, or bumps into a ribbon end leaning over from next door.

**Goal and win.** An unbroken ribbon. I keep only seeds with exactly one such pose. Scrambling is just turning.

**Parts (13).**
- A 44 mm core cube with a hollow centre.
- Six plates, 44 mm square and 7 mm thick, printed ribbon up.
- Six snap pins, printed lying down.

**Assembly.** Build it joined, so the ribbon shows where each plate goes. Press each plate straight on, then push its pin through into the core, where barbs open in the hollow. Springy strips in the plate grip the pin's square neck and give four clicks.

**Moves and block.** Where the ribbon crosses an edge, one plate carries it over as a 14 mm wide strap. While a strap lies there, the neighbour's sharp corners hit it and no second strap can arrive. Rounded corners slip past. The stop is about 6 mm deep, the strongest of my three.

**Insight and depth.** The thing you are completing is the thing that locks you. Each strap laid across an edge can pin the next face, so work backwards from a face that is free in the finished pose.
- All 4,096 poses were searched. The example seed reaches 1,632, averages 12.8 quarter turns (21 at most) and leaves 2.4 of six faces free on average. A harder one averages 20.6 (38 at most).
- The progress-only player solves 1.2%.
- The seed sets the ribbon's path, which plate carries each crossing, and which corners are round. Of 157,875 random designs, 19% had a single win.

**Theory.** `crossbar.md` (the lock), `handoff.md` (one part with two jobs, here picture and lock). `crossbar_retract.md` warns that travel can be cheaper off the grid, and it was. Half-turned faces opened no new positions but shortened some routes, usually by under 10%, so keep only seeds without that (7 of 24 in one run).

**Prior art.** Keister and Moonstone, above. The [Irreversible Cube](https://twistypuzzles.com/cgi-bin/puzzle.cgi?pkey=3964) is a 2x2x2 whose turns lock and unlock neighbouring faces. A [maze cube](https://www.randelshofer.ch/rubik/virtual_cubes/rubik/picture_cubes/maze_cube.html) (seen by title) puts a path on an ordinary Rubik's Cube. I found none where the picture's own ends pin the faces.

**Biggest risk.** Small pins and click strips take the whole twist. I estimate 1.2% strain in the strips by hand. Cheapest check: a beam calculation, then a sweep of the real meshes.

| Face value | Hardware | Win | Feel | Reset | Depth | Procedural | Printable |
|---|---|---|---|---|---|---|---|
| 8 | 10 | 9 | 8 | 10 | 8 | 9 | 8 |

---

## 3. WORD TOWER

**Pitch.** Eight turning bars form a tower that spells your four-letter word, one letter on each side.

**First ten seconds.** They see chunky, broken letters. They twist one of eight square knobs on top, and part of a letter changes. A corner bar changes two at once.

**Goal and win.** Four clean letters. With a second word built in, such as WORK and PLAY, finishing one is the start of the other.

**Parts (10), about 60 x 60 x 90 mm.**
- A base with eight pegs and a centre post.
- Eight bars, 18 mm square, printed standing. Scoops have 45-degree roofs.
- A cap with eight holes, printed flat.

**Assembly.** Drop the bars onto their pegs in the solved pose. Press the cap over the knobs until it snaps onto the centre post. It holds every bar in, and its springy strips click on each neck.

**Moves and block.** Each side has five cells. Flat cells draw the letter and scooped cells are its background. At each level every upright edge is sharp or trimmed. A sharp edge passes only where the neighbour shows a scoop, and all five levels must clear at once.

**Insight and depth.** The background of the letters is the doorway. A solid stroke is a wall, so strokes must turn away before sharp edges can pass.
- All 65,536 poses were searched. LOVE at two settings averages 12 turns (25 at most) and 28 (41 at most), with about five of eight bars free. WORK to PLAY takes 21.
- The progress-only player solves 6.4% and 2.2%.
- The player picks the word and the difficulty. A one-word tower took about a second to generate.

**Theory.** `comb_fit.md` (several lanes, and every lane must clear), `crossbar.md` (the lock), `handoff.md` (two letters share each corner bar).

**Prior art.** Rotating-prism billboards are the everyday cousin. By title only I saw a toy with [turning tower blocks](https://www.babipur.co.uk/collections/toys-learning-puzzle-toys/products/bajo-four-towers-turning-blocks) and a [Spinning Word Puzzle](https://embed-3dwarehouse-classic.sketchup.com/model/88036e1251fc778e33d9eeb165d0d1e2/Spinning-Word-Puzzle) model. I found none whose letter cells lock each other, though one MakerWorld hit would not open.

**Biggest risk.** A soft stop. My first version was unreadable when rendered. Gaps of 2 mm fixed that, but the stop is now 1.6 mm deep and a bar rocks about 16 degrees before it hits. The rule held with bars 0.3 mm undersize and 0.6 mm further apart, and failed at 0.9 mm. Cheapest check: the same mesh sweep, plus renders of all 26 letters. A badly scrambled tower may also not look like letters at first.

| Face value | Hardware | Win | Feel | Reset | Depth | Procedural | Printable |
|---|---|---|---|---|---|---|---|
| 7 | 8 | 10 | 7 | 10 | 8 | 10 | 8 |

---

## For whoever builds these

Everything is in `/home/user/swarm/scratch/optical/`.

- **Pictures:** `hill.png` (Dome: jagged, dome, flower), `ribbon_views.png` (left joined, right scrambled), `tower_v2.png` (left solved L and O, right scrambled).
- **Programs:** `hill2.cpp` (Dome search, looseness check), `ribbonloop.cpp` (Ribbon Cube search with the half-turn check), `tower5.cpp` (Word Tower), `greedy.cpp` (progress-only player), `centre.cpp` (centre-post test), `render4.cpp` (pictures).
- **Dome outline:** 40 mm across flats, 41 mm between centres, sharp corners at radius 22.9, rounded corners at 20.35, scoops cut at radius 23.55 about the neighbour's axis. That leaves a 0.65 mm running gap. A gap of 0.35 mm seized with outlines 0.25 mm oversize. The pictures were made at 0.35 mm. Both seeds were rechecked at 0.65 mm, with outlines 0.3 mm over and under size.
- **Dome seeds:** post 0 is the centre, and posts 1 to 6 sit at 0, 60, up to 300 degrees. Bit k of a side number is the side facing 60k degrees in the dome pose (1 means flat). Bit k of a corner number is the corner between sides k and k+1 (1 means sharp).
  - Easier: corners `0 36 2 9 33 50 24`, sides `51 27 42 35 43 61 22`.
  - Harder: corners `45 47 52 51 58 29 51`, sides `9 18 51 26 38 45 14`.
- **Ribbon Cube example** (arguments for `render4 ribbon`): straps `12 8 12 0 0 8`, ribbon ends `12 12 12 9 9 9`, sharp corners `15 15 14 15 11 15`. Half-turns open no shortcut in this seed.
- **Word Tower examples:** `L12.txt` and `L28.txt` (LOVE, average 12 and 28 turns), `WP22.txt` (WORK to PLAY).
- **Dome surface:** use slopes of about 25 to 35 degrees. On shallower tops, layer steps would spoil the smooth feel.

---

## Killed, and why

**A pattern worth keeping:** when the goal is the tightest fit, the puzzle tends to come apart in a straight run. When the goal is one pose among equals, with parts turning in place, real depth appears.

- **THREE COGS** (touching gears with missing teeth, bites meet to drop a marble): a real marble hole cut the average depth to 3 to 5 strokes, and long teeth left cogs stuck between clicks. [Tri-Gears](https://www.puzzleforge.com/wp/?p=157) is a relative.
- **FULL CIRCLE** (broken rings that close on spokes): about 1,100 random designs took 4 to 15 strokes and never needed a step back.
- **BROKEN PLATE** (four sliding shards whose crack is the lock): about 25 million crack shapes, none ever needed a step back.
- **BROKEN HEART** (two halves, free to slide any way): about 12 million cuts, never more than 3 strokes.
- **SQUARE DANCE** (nine square pillars with scooped sides): it works, up to 36 turns, but Dome does the same job and looks better. Keep it as the fallback.
- **HEART AND STAR** (six bars in a frame, a picture on each side): it works, 26 turns from one to the other, but it is a flat Word Tower.
- **PLAIN SIX-FACE CUBE** (edge tabs, no picture): replaced by Ribbon Cube.
- **TWIST VASE** (slices that drag each other): one combination-lock insight, then routine.
- **SPYGLASS** (holed discs that line up): either each ring is set on its own, or it becomes Lantern.
- **CUT BOLT** (a nut on a broken thread): one insight, and it is likely to bind.
- **GIMBAL COIN** (nested rings that want to lie flat): a long forced sequence, and fiddly.
- **STILL WATER** (cam waves that cancel to flat): two or three dials searched by eye, with many tiny parts.
- **HOLE IN THE WALL** (match an outline to pass): each part is set independently, so it is trivial.
- **MOIRE SLIDER**: one thing to slide and nothing resists.
- **SHADOW OBJECT** (three outlines from three sides): needs a lamp, and the pegs are loose or trivial.
- **TELESCOPING DOME**: a set of separate little mazes.
- **GAPLESS TOWER** (wavy joints that want to close): every joint is independent.
- **CROSSING CIRCLES**: a known class, hard to hold together, and hunter 01's ground.
- **NINE WINDOWS / ECLIPSE**: a copy of Trapdoor.
- **FLAP ENVELOPE**: plastic hinges are too slack to enforce the folding order.

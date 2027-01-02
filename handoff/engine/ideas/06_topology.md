# 06 · Trapped things: keys, locks and posts

**My bet is KEY BUNCH.** Everyone has fought a key off a ring. This one is four flat prints with nothing to assemble, and the medium version takes 23 slides.

**Status: computed, not printed, not played.** Programs and the example designs (`keybunch23.txt`, `keybunch46.txt`, `plate36.txt`, `lift35.txt`) are in `/home/user/swarm/scratch/topology/`. A second, separately written program (`second_check.py`, `lift_check.py`) agrees on all four.

- **Shortest** comes from a complete search of every position. One slide or move is one part going one way, any distance.
- **Lazy play** (a test borrowed from file 04) means I also tried every repeating rhythm of up to five or six moves, aimless play, and a player who mostly does what looks like progress. None of the rhythms solved any of the three.

| Score, 1 to 10 | Face value | Hardware | Win | Feel | Reset | Depth | Seeds | Print |
|---|---|---|---|---|---|---|---|---|
| **KEY BUNCH** | 10 | 9 | 10 | 8 | 8 | 8 | 10 | 9 |
| **LATCHKEY** | 10 | 9 | 10 | 8 | 8 | 8 | 9 | 8 |
| **LIFT** | 9 | 10 | 10 | 9 | 9 | 9 | 10 | 7 |

**Overlap.** KEY BUNCH, LIFT and ALL RISE (file 13) obey one law: several parts must share one height. They could share one solver. I would build KEY BUNCH first and at most one of the others. LATCHKEY is unrelated.

## 1. KEY BUNCH

**Three jagged keys share one tight ring. Take one off.**

**First ten seconds.** Three chunky old-fashioned keys, about 10 cm long, lie face to face in a small flat ring. You pull one. It slides until a tooth hits the ring. You pull another and the ring hops up.

**Goal and win.** A key comes away in your hand. The second needs only 3 more slides (7 on hard), and the last falls out.

**Parts (4), all printed flat.** Three keys, 5 mm thick, with teeth in 3 mm steps. One ring, 5 mm thick, with a 20.8 x 16 mm opening. A low V-shaped rib on each key runs in a groove in the next, so keys only slide lengthwise. Without it each key would find its own height and the puzzle would vanish. Thread two keys, feed in the third where the marks line up, push all three home. Handles block one end and teeth the other. Weak spot: the middle key is half hidden, so you read its teeth along the edges.

**Moves and what blocks them.** Slide a key, or let the ring ride up or down. A tooth pointing up needs the ring high. A tooth pointing down needs it low. It cannot be both.

**Insight and depth.** Any key alone slides straight off. Together, stop asking "which tooth is stuck?" and ask "high or low?" To pass one key's peak, the others must first stand where the ring may be high, often by going back in.

| Keys, stops, ring heights | Shortest | Changes of direction | Positions |
|---|---|---|---|
| 2, 9, 5 | 14 | 5 | 44 |
| 3, 9, 5 (medium) | 23 | 10 | 186 |
| 3, 9, 6 (hard) | 46 | 23 | 221 |

On medium, remove any one key and the other two come apart in 7 to 14 slides. Half of aimless players need over 1,000 slides. Mostly pulling outward needs over 10,000.

**Reset.** Push the key back in and fiddle. Every slide can be undone, so you cannot get stuck.

**Seed.** It cuts new teeth. Shortest slides and forced step-backs set the difficulty.

**Theory.** `height_bounds.md` (parts that share one height, and why step-backs multiply), `embodiments.md` (how crooked it may sit), `human.md` (forced setbacks), `cage_tolerance.md` and `motion.md` (test fat and thin parts).

**Prior art.** The law is the [mountain climbing problem](https://en.wikipedia.org/wiki/Mountain_climbing_problem). William Hu's [Simultaneous Maze](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzSimultaneousMaze.html) works three keys at once in a partly hidden maze. Hanayama's [Cast Key Ring](https://www.puzzlemad.co.uk/2011/05/hanayama-cast-key-ring.html) shares only the name, so avoid that name. I found no toothed bars sharing a ring.

**Biggest risk.** A leaning ring could sit over two different teeth. I tested real outlines with sloped tooth corners, lean up to 20 degrees and 2 mm of play: medium still needs 21 slides, hard 39. Next, add sideways roll, then print two keys and a ring.

## 2. LATCHKEY

**A key stands one stop from its keyhole. Getting there takes 36 moves.**

**First ten seconds.** An 8 cm plate is covered in low walls, with a slot winding through it like a gear-shift gate. A key is stuck in the slot, right beside the keyhole, with no way straight across. You slide, turn, push and pull it.

**Goal and win.** The key comes out in your hand.

**Parts (3).** Two plates, printed walls up and pressed back to back with pegs. One key, printed flat. It has two arms, one in front of the plate and one behind. Both point the same way, so the front arm always shows where the hidden one is. The keyhole is the only way in or out, and the back arm keeps the key there.

**Moves and what blocks them.** Slide along the slot, turn a quarter, push in, pull out (4 mm). Pushed in, the front arm sits among the front walls and the back arm floats free. Pulled out, the reverse. So you pass a wall on one face by using the other. A spot walled on both faces is 13 mm thick and the gap between the arms is 10.2 mm, so tilting never helps.

**Insight and depth.** Work back from the keyhole: which way must the key face when it arrives? Then leave. Six of the 15 slides lead away, into side streets where there is room to turn. Every route switches faces at least 8 times. Make either face smooth and it falls to 7 moves or fewer. About three ways on at each of 190 positions, and a third of legal moves lead closer. Of 501 simulated players who mostly headed for the keyhole, 69 got out within 20,000 moves.

**Reset.** Push the key back in and wander. Every move can be undone.

**Seed.** Slot route, walls on both faces, keyhole place and facing. Shortest moves and forced face switches set the difficulty: up to 31 moves on 3 x 3 stops, 48 on 4 x 4.

**Theory.** `wire_projection.md` (a slot may branch but never close a loop, or a piece of plate falls out), `rings.md` (two decks, each passing what the other blocks), `motion.md` and `cage_tolerance.md` (clearance tests), `human.md`.

**Prior art.** Oskar van Deventer's [Hysteresis Key](https://puzzlemaster.ca/browse/novelty/16501-hysteresis-key) (push and pull only) and [Keymaze](https://www.puzzlemaster.ca/browse/novelty/maze/10951-oskar-s-keymaze). Hanayama's [Cast Laby](https://www.puzzlemad.co.uk/2012/07/hanayama-cast-laby.html) has a maze on both sides, worked together. Here either side will do. [Key Maze](https://www.creativecrafthouse.com/key-maze-wood-model-traps-a-key-until-puzzle-is-solved.html) guides a rod to a finish hole.

**Biggest risk.** A floppy key: along the slot it can lean about 20 degrees. I tested the real outline at every angle, upright: no shortcut until each arm is 0.6 mm too thin per side. Next, repeat with lean, then print a 2 x 2 corner.

## 3. LIFT

**Three carved posts hold one plate. It rises only when all three let it.**

**First ten seconds.** Three upright posts with zigzag grooves pass through a plate near the foot. You lift the plate by its knob. It climbs a step and stops. You twist a post, it turns a little, and now the plate climbs again.

**Goal and win.** The plate comes off the top in your hand. Put it back and work it down to the foot: that is the next puzzle.

**Parts (8).** Three posts, 30 mm thick and about 95 mm tall, printed upright. A base, three caps, and a plate with a knob in the middle. Posts drop into the base and caps press on from below. Each hole in the plate has one pin at its lower edge, which rides in that post's groove. The plate goes on from the top, where each groove has one open mouth. Groove roofs slope at 45 degrees, so no supports.

**Moves and what blocks them.** To raise or lower the plate, all three pins need an upright groove. To turn a post, its pin needs a level groove. Otherwise the pin meets a wall or a roof. Let go and the plate simply rests on its pins.

**Insight and depth.** Each post alone is easy: 7 moves. All three together need 35 (18 lifts, 17 turns), and the plate must change between up and down 8 times. One post's detour drags the others along, so first turn them to where they can afford to follow. Of 301 simulated players who mostly lifted, one got out within 20,000 moves.

**Reset.** All 1,296 positions connect. Nothing can go wrong, and any fiddling is a fair scramble.

**Seed.** It carves new grooves. Posts, levels, shortest moves and forced step-downs set the difficulty. One search reached 127 moves.

**Theory.** `height_bounds.md` (shared height), `embodiments.md` (the plate may sit almost a full level crooked without opening a shortcut), `human.md` (down to go up).

**Prior art.** ALL RISE in file 13 is the same law on a flat plate, and already suggests wrapping it round a column. Here the posts turn. The [Simultaneous Maze](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzSimultaneousMaze.html) is the nearest product I know. One quick search found no plate riding on turning posts, which proves little.

**Biggest risk.** Binding like a drawer. By the usual drawer rule a 12 mm plate jams if lifted more than about 17 mm off centre (friction 0.35), hence the middle knob. Tilt looks safe: 0.35 mm of play gives under 3 mm across the posts, against 12 mm levels. Next, a friction and tilt sweep, then print one post and a collar.

## For the other hunters

- **Flat cards crossing at right angles lean.** My FORK (below) looked superb until I let its frames lean. Anyone crossing slotted plates should test that.
- **Padlock.** Sliding tumblers around a shackle would be a fine skin for ALL RISE: everyone knows a padlock should open.
- **One-way snap door.** A flap that is easy in and hard out, as in the Hysteresis Key, could reset any get-it-off puzzle in a second. Thin PLA springs may tire.

## Killed

- **FORK**, pull a fork out of two crossed slotted frames: 35 slides on paper, but 5 once a frame can lean about six degrees, which ordinary clearance allows.
- **Three closed cards through each other**: three closed loops linked that way can never part, so one had to become the fork.
- **BOTTLENECK**, three knobbly sticks side by side in a ring: the knobs collide outside the ring. Stacking them face to face gave KEY BUNCH. A round mast version reached only 9 slides.
- **WAVES**, smooth wavy slats in one ring: pretty, but my search never passed 11 slides.
- **TURN ROUND**, a key in its keyhole facing backwards: my search never passed 7 moves. A key with room to drive out and back also has room to turn nearby.
- **TURNKEY**, a key turning slotted lock discs: at most 15 slides on a 4 x 4 board, with no branches. With two keys, 18 slides and about 50 positions.
- **WRENCH**, a spanner that turns nuts out of its way: best routes touch one nut, so it is a plain maze.
- **SNAG**, a hook that must swallow posts to pass: one swallow was the most ever needed.
- **REVOLVING GATES**, a trapped puck pushing turnstiles: up to 82 steps, but many small parts, and ThinkFun's [Turnstile](https://mypuzzlecollection.blogspot.com/2014/01/turnstile.html) exists. My first reserve.
- **PICTURE HANGING**, pull any one pin and it all drops: a lovely trick to design, but nothing to play, and rewinding cord is fiddly.
- **CORD AND BEADS**: hand lacing, and no solver can prove the shortest way.
- **LEASH**, two knobs joined by a cord round posts: the cord pinches and slips.
- **TOTEM**, a toothed ring on a notched tower: blind twisting.
- **RING ON TURNING DISCS**: you can always turn the next disc to match.
- **RELAY ON A 3D CAGE**: only distance in a tree of gates.
- **HOLONOMY MAZE**: [exists](https://allardspuzzlingtimes.blogspot.com/2021/10/holonomy-mazes.html), needs supports, close to Roll.
- **STAR LAPS**, a star wheel rolling round toothed islands: it slips, and it is close to Roll.
- **TONGS**, a ring on squeezable grooved arms: Dials in another body.
- **CROSSCUT**, two toothed plates at right angles: this is [Cast Keyhole](https://www.puzzlemaster.ca/browse/metalpuzzles/metal/8577-cast-keyhole), and leaning cheats it.
- **MUSHROOM PLATES** stuck face to face: a small maze nobody can see.
- **PLATE ON THREE BARS**: one token on a small grid.
- **PULL-OUT PINS**: pulling a pin never hurts, so grabbing wins.
- **PUZZLE RING**: linked bands do not print without supports.
- **JACK IN A SLOTTED CUBE**: Oskar's Cube already does it (from memory).
- **INCHWORM ON KEYHOLES**: one forced corridor.
- **BALL IN A GROOVED HOOP**: nobody can picture it.
- **BENT NAILS**: they move every way at once, so nothing can be proved.

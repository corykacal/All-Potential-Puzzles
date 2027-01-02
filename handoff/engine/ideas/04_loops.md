# 04 · Loops, tracks and sorting

**Status: computed, not printed, not played.** Position counts come from exact searches. Two separately written programs agree on the ten-and-ten FREEWHEEL board. Sizes come from 2D arithmetic, not a 3D model. Code is in `/home/user/swarm/scratch/loops/`.

| | Pitch | Why it made the cut |
|---|---|---|
| **1. FREEWHEEL** (my bet) | Two crossing rings, each with a doorway cut to the shape of the pegs that belong there. Sort them until both rings run free. | The rule is also the goal, and you can see both. |
| **2. CLOVER** | One knob joins three loops into one long loop and splits them again. Get each height home. | The best surprise in the hand. |
| **3. CROWN** | A ring of posts and a revolving door. Short ones slip through it, tall ones must ride it. | One loop, one knob, very deep. |

**A lesson for the other ideas: a long shortest solution does not prove a good puzzle.** My first FREEWHEEL, two rings of ten, could need 33 pushes. Yet pushing each ring in turn until it clacked solved nearly one mix in four. So I also tested lazy play: fixed rhythms, random pushes, and always taking the best-looking push.

*A move is one push of one loop, any distance, or one click or half-turn of a knob.*

---

## 1. FREEWHEEL

```
        +-----------+
        |  ring B   |      X  crossing
  +-----X-----+     |      G  gate: one doorway over each ring
  |     |G    |     |
  |     |     |     |
  |     +-----X-----+
  |  ring A   |
  +-----------+
```

**First ten seconds.** Two crossing loops hold a jumble of bells (fat at the bottom) and mushrooms (fat at the top). A small gate has a bell-shaped doorway over one loop and a mushroom-shaped one over the other. Push any peg and its whole ring slides until a wrong peg clacks into the doorway. It reads like a toddler's shape sorter.

**Goal and win.** One ring all bells, the other all mushrooms, with two thin pins that fit both doorways resting on the crossings. Then each ring runs right round without a clack. Only one arrangement does this.

**Parts and assembly.** 25 pieces, all printed upright without supports:
- **Base:** 93 mm square, with undercut grooves.
- **Island:** the deck inside the overlap.
- **Gate:** one L-shaped part with both doorways.
- **22 pegs:** 10 bells, 10 mushrooms, 2 pins, on 13.7 mm feet tapering at 45°.

Drop the pegs into the island's hole and slide them under the groove lips. The island presses in last and traps every foot. The gate pushes into sockets and holds by friction.

**Moves and what blocks them.** A full ring moves as one. A half-moved ring leaves a peg's side across the crossing, which blocks the other ring. A wrong peg overlaps its doorway by at least 1 mm per side. It stops right on the crossing, where the other ring can carry it off.

**Mixing.** Lift the gate out, give each ring five spins, push it back.

**Insight and depth.** All 42,678,636 arrangements can be solved: longest 46 pushes, average 25.9, about four choices each time. Pushing to the clack cuts about eleven wrong pegs to five, then stalls. It solved none of 1,000 mixes, and most random runs were unsolved after 30,000 pushes. With one to four pegs wrong, at least 90% of positions must get worse before they get better.

**Seed and difficulty.** Ring sizes and the spacing of the crossings change the puzzle. Loop shapes (squares, rectangles, L-shapes) and peg outlines change only the look. Every board must pass the lazy-play test: with rings of 10 and 14, a fixed rhythm solves a third of mixes. Turning the same gate to the crossing's outer corner gives an easier game (longest 29, average 14.1).

**Theory in the hand.**
- `comb_fit.md`: outlines work as keys.
- `rotations.md`, `partial_actions.md`: a push is legal only if the peg at the door fits.
- `human.md`: the visible count of wrong pegs must rise near the end.
- New here: on six small layouts, 48 of 362 door placements kept every mix solvable, exactly those with both doors at one crossing. So the gate is one piece. This is search evidence, not a proof.

**Prior art.** [Hungarian Rings](https://www.jaapsch.net/puzzles/rings.htm) and [US4509756](https://patents.google.com/patent/US4509756) have crossing loops without doors. Three searches found no ring puzzle with shape-selective doors. Two patents that may be related, US4221386 and US746193, are still unread (shared fetch limit).

**Biggest risk.** Feet more than about 0.3 mm too wide jam the ring, and loose ones line up badly at the crossings. In 2D, each ring's total slack stays at 3.6 to 4.0 mm all the way round and the gate clears every peg by 0.6 mm. Next: a 2D contact simulation with feet varied by ±0.1 mm, then print one crossing, the gate and six pegs.

**Scores.** Face value 9 · hardware 10 · win 9 · feel 8 · reset 9 · depth 9 · procedural 8 · printable 8

---

## 2. CLOVER

**First ten seconds.** Three round loops of plain posts meet at a central knob. The posts come in three heights, all mixed up, and each loop passes under its own arch: low, middle or high. Click the knob and the three loops become one long loop, so a push now sends posts from leaf to leaf.

**Goal and win.** Each leaf holds one height, matching its arch. You see three level terraces, and every leaf spins freely.

**Parts and assembly.** 21 pieces, all printed upright:
- **Base:** about 103 mm across, arches printed on (12 mm bridges).
- **Rotor:** the knob, with three curved grooves for two posts each.
- **Pin:** holds the rotor down.
- **18 posts:** six each of 6, 11 and 16 mm.

Slide four posts into each leaf through the open well. Load six into the rotor, lower it in and press the pin up from below. The groove lips hold the posts. A sprung arm clicks every sixth of a turn.

**Moves and what blocks them.** Push a loop or click the knob. A post taller than an arch stops against it. Between clicks the rotor's grooves face solid wall, so nothing slides. A post halfway across the rotor's edge stops the knob.

**Insight and depth.** All 17,153,136 arrangements can be solved: longest 20 moves, average 13.8, about nine choices each time. The best of 16 fixed rhythms solved 0.7% of mixes, and at least 90% of random runs were unsolved after 20,000 moves. The insight is merge, shift, split. Each shift takes as many posts out of a leaf as it brings in, so the last swapped pair cannot simply trade places. That takes five to seven moves.

**Seed and difficulty.** The seed sets the number and length of the leaves and the arch heights. Boards look alike, its weak point. Hand mixing gets only about eight moves deep, so the arches may need to be one lift-off collar. Shaped doorways were worse than arches: one rhythm solved 24%.

**Theory in the hand.**
- `weave_puzzle.md`, Night Line in `hand_trial.md`: a switch changes how many closed loops a track has. Here you watch three become one.
- `rotations.md`: the knob's position and the posts at the arches decide what can move.

**Prior art.** [Trio](https://www.jaapsch.net/puzzles/trio.htm) has three rings of ten around a turntable. In [Orb-It](https://jaapsch.net/puzzles/orb.htm), turning one half rejoins the tracks into separate loops or a single circuit. [Astrolabacus](https://www.jaapsch.net/puzzles/astrolab.htm) changes its loop by folding. I found none with height arches.

**Biggest risk.** Slack. Each closed leaf has 1.4 mm of play, but the joined loop has 4.3 to 6.7 mm, so posts may sit off-centre at the rotor's edge and stop the knob. Cheapest check: a 2D contact simulation that turns the rotor from the worst slack.

**Scores.** Face value 8 · hardware 10 · win 9 · feel 9 · reset 7 · depth 8 · procedural 6 · printable 7

---

## 3. CROWN

**First ten seconds.** An oval ring of posts in three heights makes a jagged skyline. Beside it the rim rises and falls in one clean hill. A round table sits in the track with an upright handle across it, like a revolving door with an opening low down. Push: short and middle posts slip through, a tall one bumps. Turn the handle half a turn and four posts change ends.

**Goal and win.** Every post is level with the rim beside it. Run a finger round and feel no steps. It works with your eyes shut.

**Parts and assembly.** 19 pieces, all printed upright:
- **Base:** 106 × 84 mm, with groove and rim.
- **Table:** 56 mm across, one print with its handle (12 mm bridge).
- **Pin:** holds the table down.
- **16 posts:** six low, six middle, four tall.

Slide twelve posts into the track through the open well, stand four on the table, lower it in and press the pin up from below. Assemble it solved, because play cannot reach every order.

**Moves and what blocks them.** Push the ring, or turn the table half a turn. Tall posts are about 5 mm too tall for the opening. A stud in a half-circle groove gives two hard stops, so the track always lines up. In between, the table's groove faces solid wall.

**Insight and depth.** Play reaches 1,453,452 orders: longest 41 moves, average 22.5, about six choices each time. Without the barrier the same ring never needs more than 19. Most random runs were unsolved after 20,000 moves. The insight: a tall post cannot pass the handle alone. It must be carried, and its three neighbours are carried and reversed with it, so you choose the passengers first. The last swapped pair takes 12 moves on average.

**Seed and difficulty.** The seed sets the hill's shape, the opening height and 16 to 18 posts. Boards look alike, its weak point.

**Theory in the hand.**
- `rotations.md` warns about a token "too tall for a passage". Here that is the whole puzzle.
- `hand_switch.md`: a turning key carries whatever it holds.

**Prior art.** It descends from [Top Spin](https://jaapsch.net/puzzles/topspin.htm) and two turntable tracks, [US332211](https://patents.google.com/patent/US332211) (1885) and [US753266](https://patents.google.com/patent/US753266) (1904). Two searches showed no height-selective turntable, but I read only the titles of most results.

**Biggest risk.** A tall post pushed near its top can tip and bind. Simple statics puts the limit about 23 mm above the groove floor (13.7 mm foot, friction 0.3). Tall posts reach about 21 mm, which is close. Cheapest check: redo that sum with the final foot and higher friction, then print one tall post and 50 mm of groove.

**Scores.** Face value 8 · hardware 10 · win 9 · feel 8 · reset 9 · depth 9 · procedural 6 · printable 8

---

## Killed

- **BRIDGES as given** (two heights, one low arch): it works, but two rings of ten never need more than 15 pushes. Use it as FREEWHEEL's starter.
- **FREEWHEEL with doors at different crossings:** lazy play fails, but more than one mix in ten cannot be solved.
- **BOLT** (two racetracks joined by a sliding bolt): strong reserve, longest 23 moves, but the pegs parked in the bolt are a confusing third place.
- **FREEWHEEL BALL** (three belts round a sphere): opposite pegs stay opposite, leaving 7,560 arrangements. A bigger one could be a deluxe follow-up.
- **AMPHITHEATRE** (a roundhouse with spokes): it is only digging, and the handle as a bridge changed nothing.
- **ONE LEFT OVER** (stepped bays, one peg too many): a lovely start, but never more than 13 moves.
- **SNAKE** (a chain that turns round in a loop): 82 positions, so wandering solves it.
- **KNOTWORK** (a rotor at every crossing of a knot): beautiful seeds, but three or more rotors multiply the fit risk.
- **VERNIER** (geared rings and a revolving door): greedy cranking solves it.
- **Single ring with a passing bay:** it is just bubble sort.
- **MOBIUS TUNNEL** (pegs flip over inside a twist): the twisted groove cannot be split into two printable halves.
- **FLIP DRUM** (flip groups of two-faced pegs): too close to Quilt and Toggles.
- **M12 SHUFFLE** (two fixed shuffles of twelve pegs): no small moves, so it is blind trial.
- **MAYPOLE** (cords braided round pegs): loose cord is fiddly.
- **GEAR PUCKS** (toothed pucks on a toothed track): they lose mesh at every crossing.
- **KISSING DISCS** (discs that block each other with bites): TRAPDOOR and LANTERN again.
- **KEYHOLE TRAFFIC** (one empty cell, shaped gaps): an ordinary sliding puzzle. FREEWHEEL does the same rule more smoothly.
- **SEE-SAW DOOR** (one ring opens the other's door): the rule is hidden.
- **CLOVER with its knob as a low roof:** at most 26% of arrangements can be reached.
- **TUNNEL CARS** (cars that drive under each other): on a single line the order barely matters.
- **C-BEAD ON A TWISTED WIRE:** few positions and a hard print.
- **URCHIN** (the ball with heights): same opposite-peg problem.
- **Railway sidings** (Inglenook, Y-shunt): well known, and I had nothing new to add.

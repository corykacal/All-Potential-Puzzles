# 10 · Touch: puzzles you solve by feel, sound and deduction

**Status: computed, not printed and not played.** A second, separately written program confirmed the three LOCKSMITH examples, one BEARINGS maze and the TALON ring. Dimensions passed worst-case arithmetic, not a 3D model. Everything is in `/home/user/swarm/scratch/touch/`: exact example layouts in `final.py`, `bearcheck.py` and `taloncheck.py`, generators in `keyloop.c`, `drops4.c` and `talon.py`.

| | Pitch | Why it made the cut |
|---|---|---|
| **1. LOCKSMITH** (my bet) | Every slot recuts the key. Cut it to fit the last one. | Most depth per part. A new puzzle is one new block. |
| **2. BEARINGS** | The maze is inside, the map is outside, and the map is turned the wrong way. | Safest print: three big parts. |
| **3. TALON** | Five claws hold a stone. One ring moves them all. Make all five let go at once. | Clearest goal, least depth. |

---

## 1. LOCKSMITH

**First ten seconds.** A block with four slots, and a chunky key. A raised frame surrounds three slots with one side missing, and the key's top is that side. You push the key into the fourth slot and it stops dead: two of its five pegs have hit solid rails. Another slot lets it through with two clicks, and two pegs have jumped across.

**Goal and win.** Seat the key in the fourth slot so its top closes the frame. *Sighted:* the gap is the key's shape. *Blindfolded:* fingertips feel which grooves are filled and where each mouth has rails, and every click is one peg crossing.

**Parts and assembly.**
- **Block:** one print, slots upright, about 85 × 41 × 50 mm. Five lanes per slot, rails on the left or right wall.
- **Key:** 17 × 34 × 62 mm, two halves printed split face down, five grooves along each outer face.
- **Five pegs:** 12 mm, printed flat, each with a stop collar and a thin sprung cheek that clicks.

Lay one half grooves-down, drop the pegs through its windows, then press the other half on over two dowels to trap the collars. A bevelled edge lets the key in only one way round.

**Moves and what blocks them.** Push the key through from either end, or part way and back. At a mouth, square rail ends stop a peg on that side. Deeper in, 30° ramps shove it across. Pegs sit 0.5 mm below the face, out of reach of fingers but not of a pen tip.

**Insight and depth.** Each peg answers only to its own lane, so one push teaches up to five facts. Then you plan: fixing one peg spoils another, up is not the reverse of down, and turning back half way is different again.

| Example | Pegs, slots, cells deep | Shortest, in strokes | Key shapes in play | Player who reasons by lane | Player who never generalises |
|---|---|---:|---:|---:|---:|
| Easy | 4, 2, 3 | 6 | 8 | 9 | 61 |
| Medium | 5, 3, 3 | 12 | 25 | 14 | 354 |
| Hard | 5, 3, 4 | 18 | 32 | 33 | 1,078 |

Both players are simulated, with perfect memory. In all three, the shortest solution is unique, every slot is needed, there are no dead ends, and a solved key can be scrambled back to the start. Every solution must at some point get two pegs worse than its best so far (three in Easy). The seed changes only the block; difficulty is shortest strokes plus that forced step back. A torch shows the rails, which is fair: the planning remains.

**Theory in the hand.** `comb_fit.md`: every lane must clear, so the mouth refuses your key. `hidden_state.md`: each click rules things out. `human.md`: the forced step back. `model_contract.md`: no dead ends. `handoff.md`: every slot is needed.

**Prior art.** Nearest is Oskar van Deventer's [Hysteresis Key](https://puzzlemaster.ca/browse/novelty/16501-hysteresis-key) ([web version](https://clickmazes.com/hk/new-hk.htm)), where slopes push one pin through a maze. See also [Tern Key](https://cubicdissection.com/products/tern-key-2009) and [Labyschloss](https://kubiyagames.com/products/labyschloss-lock-maze). Four searches found no key whose own teeth are reset by slots, which is not proof.

**Biggest risk.** Pegs that jam, or click too stiffly or weakly. Two earlier sets of dimensions failed on paper. These (4.0 mm stroke, 4.3 mm rails, 4.7 mm grooves, see `fit4.py`) survive ±0.2 mm errors, but with only 0.1 mm spare when rails press from both sides. Check: slide the 2D peg outline down every lane, then print a one-lane coupon.

**Scores.** Face value 8 · hardware 8 · win 9 · feel 8 · reset 9 · depth 9 · procedural 10 · printable 7

---

## 2. BEARINGS

**First ten seconds.** A knob on a round tower carries an arm that points at a raised maze map. You turn the knob and the pointer glides along a corridor, then straight through a wall of the map. A moment later it stops dead where the map shows open floor.

**Goal and win.** Get the core out. It comes free in your hand, and the tower can hide a small gift. *Sighted:* a trapped core, and a map with one exit. *Blindfolded:* one finger on the relief map follows the pointer.

**Parts and assembly.**
- **Tower:** printed upright. Maze groove 2.8 mm deep in the inner wall, 12 columns by 5 rows. Plain outside, to hide the true angle. 12 teeth at the foot, 12 identical notches at the rim, 11 of them dead ends.
- **Map ring:** printed upright. The same maze in 1 mm relief, with 12 notches underneath.
- **Core:** printed knob down. One pin near the far end, and the pointer arm at exactly the pin's angle and height.

About 83 mm across. The ring drops over the tower from above, then the core goes in through the one real notch. The knob keeps the ring on with 4 mm of lift.

**Moves and what blocks them.** Twist one column, or lift or lower one row; the groove wall stops the pin. Lift the ring 3 mm off its teeth, turn it, drop it.

**Insight and depth.** The map is right, just turned. Each stop and each open step rules out some of the 12 angles, so turning the ring is writing down your best guess, and good moves split the angles still left. In three generated mazes the way out takes 11 moves with the map lined up, 16 to 23 on average when lost but playing perfectly, and roughly 90 to 130 with no map. The bottom row is an open ring road: spin there, turn the map, and you are lost again, so each win is the next start. There are 720 positions (60 cells × 12 angles). The seed changes the maze. Difficulty is route length plus the cost of being lost, both solved exactly.

**Theory in the hand.** `hidden_state.md`: plan over every angle still possible. `families.csv`, rows `returning_dial` and `reader_bound`: finding a dial's angle by touch.

**Prior art.** Hidden-groove sleeves are well known: [Revomaze](https://boingboing.net/2018/04/06/watch-how-to-solve-a-maze-hidd.html), [US4065132](https://patents.google.com/patent/US4065132) (filed 1976) and a [touch-only bottle maze](https://incoherency.co.uk/blog/stories/partypuzzling.html). [Hear Me Out](https://www.myminifactory.com/object/3d-print-65815) gives a map as a clue. I found none with a map you turn, but the page budget ran out before I could read [US5259619](https://patents.google.com/patent/US5259619), [US20100109240](https://patents.justia.com/patent/20100109240) and Revomaze's [Mapping Challenge](https://www.revomaze.co.uk/phpBB3/viewtopic.php?p=57881). Read those first.

**Biggest risk.** The pin riding over a corner. Check: sweep it along every groove edge at full play and require 1.5 mm of overlap. By arithmetic, a 2.4 mm groove leaves 1.4 mm at worst and 2.8 mm leaves 1.8 mm. Second risk: the arm snapping when dropped.

**Scores.** Face value 9 · hardware 9 · win 10 · feel 8 · reset 9 · depth 7 · procedural 9 · printable 8

---

## 3. TALON

**First ten seconds.** A disc with a stone in the middle, gripped by five claws. You turn the ring. One claw lets go. Keep turning: a second lets go, and the first grabs again.

**Goal and win.** Lift the stone out. *Sighted:* a trapped stone wants out. *Blindfolded:* each claw's outer end sits under a fingertip at the rim, flush when it has let go and hollow when it grips, so five fingers read five claws.

**Parts and assembly.** About nine flat prints, roughly 140 mm across.
- **Case:** open side up, five radial channels. The **claws** drop in from above, each with a peg on top at its own distance from the centre.
- **Ring:** printed with its five circular tracks facing up. Turned over, it sits on the pegs and traps the claws. A snap-on **hoop** traps the ring.
- **Stone:** lowered in while the claws are open. Its cap hides the claw tips.

**Moves and what blocks them.** Turn the ring either way, 12 clicks to a turn. Each peg rides its own two-lane track. One tooth pushes it to the open lane and another pushes it back, whichever way you turn; between teeth an island wall holds it. Fingers can only push a claw inwards, the wrong way.

**Insight and depth.** Each claw remembers the last tooth that passed it. So the fussiest claw must be set last, and the swings shrink: right, left, right, left, like a real safe. The five-claw ring I checked has 121 states, and its worst start needs three changes of direction. Drop any one claw and it needs only one or two. Random swinging took about 2,900 swings on average. A full turn wipes every claw's memory, so there are no dead ends. The seed changes only the ring. Most random rings are duds (42% unsolvable, 39% need no reversal), so the generator must search. Difficulty is claws and forced reversals, at most claws minus two in everything I searched. **Honest limit:** this is one strong insight. Once you have it, later rings are routine.

**Theory in the hand.** `three_clocks.md`: one shared command, easy for a few parts and hard for all. `sacrifice.md`: claws already open must close again. `families.csv`, row `drive_latch`: what stopped sliders remember. `hidden_state.md`: the full turn gives a certain starting point.

**Prior art.** The Hysteresis Key uses the same memory with one pin, and [rotary combination locks](https://en.wikipedia.org/wiki/Rotary_combination_lock) use it with hidden wheels. Two searches found nothing with several visible claws on one ring.

**Biggest risk.** A peg hopping lanes at a gap, or five tracks dragging at once. Check: sweep the peg outline against the track outline for a full turn each way at ±0.2 mm.

**Scores.** Face value 9 · hardware 8 · win 10 · feel 9 · reset 9 · depth 6 · procedural 8 · printable 7

---

## Which one to build

Bet on **LOCKSMITH**. BEARINGS scores one point more in total because it is simpler, but LOCKSMITH has the depth and the fresher idea, and reasoning beats fumbling by a wide margin. If the first print simply has to work, start with **BEARINGS**.

## Killed ideas

- **Rattle** (marble in a closed box, unknown start): shaking solves small ones, and big ones already exist.
- **Mastermind cryptex** (push depth counts correct rings): changing one ring at a time always wins, and limiting guesses needs 20 or more parts.
- **Tension lock** (feel which slider binds): a greedy climb on one pin, too close to Dials.
- **Safe wheel pack** (one knob, three hidden wheels): one left-right-left trick opens every seed.
- **Flute bottle** (four finger keys on a childproof cap): same logic as TALON with more parts.
- **Pop-sweeper** (Minesweeper by piston depth): the rule needs explaining and the hardware cannot check the win.
- **Impression key** (a key that takes marks): every tooth is independent and falls in two or three tries. It grew into LOCKSMITH.
- **Globe** (textured ball behind a finger window): plain scanning finds the hole.
- **Mole** (rods sweep a hidden marble): pushing every rod in order always works.
- **Depth-sounder** (probe on a gantry): a sweep search with no insight.
- **Crosscheck turret** (each reading swaps two parts): simple sorting always works and the goal is abstract.
- **Shell-game cups:** the search is trivial.
- **Mystery tube** (hidden cords): friction decides, and the goal is unclear.
- **Counterfeit-coin balance:** the limit on weighings is an honour rule.
- **Copycat feely box:** a pleasant toy with no puzzle in it.
- **Beat-match click rings:** one sweep finds the answer.
- **Turnouts** (hidden track switches): only eight combinations.
- **Think-a-Dot in the dark** (the 1965 toy): better when visible, and it belongs to the gravity lens.
- **Night Crossing shuttle:** one small insight, kept inside BEARINGS.
- **Sword in the stone** (half-visible maze): an ordinary maze box.
- **Hidden crossed rods:** too close to FLUSH and DRAWERS.
- **Blind cage** (free a hidden spiky ball): frustrating, and the visible version is better.
- **Jagged ring tower** (rings that nest into a gapless column): good, but visible. Worth passing to another lens.

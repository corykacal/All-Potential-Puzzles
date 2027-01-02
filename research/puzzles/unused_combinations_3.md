# Combinations that no known puzzle seems to use: the whole table

**How it was made.** 52 known puzzles and objects were written down with their choices , and a script filled the 401 pairs.
The choices come from general knowledge and are judgement calls. Only the pages linked below were opened, through a page reader
that answers questions. An empty cell means that no example came to mind and that the searches found none. This is weak evidence.

**Choices.** 1: 2p rules between two parts, 3p a rule that needs three. 2: rev reversible, one one-way. 3: sgl one part moves, lnk
linked parts, frm the frame. 4: opn nothing hidden, hlp hidden helpers that never matter, hid hidden position. 5: fix fixed rules, swi
switches, crd exchangeable card. 6: hnd hand, wgt weight, spr spring. 7: sld slide, trn turn, loo loose, hng hinge, bnd bend.
8: arr arrangement, apa taking apart, rou route, ans answer. 9: lop loops, nol none. 10: few 1 to 3 parts, mid 4 to 12, man more.

```
      2p  3p rev one sgl lnk frm opn hlp hid fix swi crd hnd wgt spr sld trn loo hng bnd arr apa rou ans lop nol
rev   LP  DC
one   SS  DC
sgl   SS  TM  LP  SS
lnk   HF  DC  DC  DC
frm   LA  --  PL  LA
opn   SS  DC  DC  DC  SS  DC  LA
hlp   kl  CL  CL  --  kl  CL  --
hid   LP  TM  LP  BS  LP  HF  PL
fix   SS  BA  LP  SS  SS  HF  LA  SS  --  LP
swi   DN  DC  DC  DC  AM  DC  TI  DC  CL  sx
crd   LA  TM  TM  LA  TM  kl  LA  LA  kl  TM
hnd   SS  DC  DC  DC  SS  DC  PF  DC  CL  LP  SS  DC  TM
wgt   SS  BA  PL  SS  SS  DN  LA  SS  --  PL  SS  DN  LA
spr   SS  DC  DC  DC  SS  DC  PF  DC  kl  LP  SS  DC  kl
sld   LP  DC  DC  DC  LP  DC  PL  DC  kl  LP  LP  DC  MX  DC  PL  DC
trn   LP  CL  LP  DN  LP  DN  LA  DN  CL  LP  LP  DN  LA  LP  DN  LP
loo   SS  TM  PL  SS  SS  DN  PL  SS  --  PL  SS  DN  TM  SS  SS  SS
hng   SS  BA  HF  SS  SS  HF  --  SS  --  HF  SS  --  --  SS  SS  SS
bnd   HF  SA  HF  FT  FT  HF  --  FT  --  HF  HF  --  jq  HF  jl  jq
arr   HF  DC  DC  DC  PF  DC  PF  DC  CL  HF  HF  DC  jq  DC  DN  DC  DC  DN  DN  HF  HF
apa   LP  sx  LP  FT  LP  BU  PL  FT  kl  LP  LP  TI  MX  LP  PL  LP  LP  LP  PL  BK  FT
rou   SS  --  HF  SS  SS  HF  LA  SS  --  HF  SS  AM  LA  SS  SS  SS  AM  LA  SS  SS  HF
ans   LP  DC  DC  DC  LP  DC  OB  DC  --  LP  LP  DC  TM  DC  DN  DC  DC  LP  DN  HF  HF
lop   HF  DC  DC  DC  TM  DC  LA  DC  CL  HF  HF  DC  LA  DC  DN  DC  DC  DN  DN  HF  HF  DC  BU  HF  DC
nol   SS  BA  LP  SS  SS  BA  PL  SS  kl  LP  SS  sx  kl  SS  SS  SS  LP  LP  SS  SS  FT  BA  LP  SS  LP
few   SS  BA  HF  SS  SS  HF  LA  SS  kl  HF  SS  SH  LA  SS  SS  SS  PL  LA  SS  SS  HF  HF  PL  SS  HF  HF  SS
mid   LP  DC  DC  DC  LP  DC  PL  DC  CL  LP  LP  DC  TM  DC  DN  DC  DC  LP  DN  BA  SA  DC  LP  AM  DC  DC  LP
man   DN  CL  CL  DN  PF  DN  PF  DN  CL  BS  PF  DN  jq  CL  DN  PF  BU  DN  DN  --  jq  DN  BU  KT  DN  DN  BS
```
Small letters: only an everyday object or toy, not a puzzle. `--`: empty (17 cells). AM Amaze (ThinkFun, maze with sliding bars); BA balance-beam puzzle; BK ring on jointed wire links (US patent 1649054, 1927); BS Battleship with pegs; BU burrs of 6 to 18 and more pieces; CL Rubik's Clock; DC Digi-Comp I; DN Turing Tumble, Dr. Nim; FT finger trap; HF hexaflexagon; KT knight's tour on a peg board; LA labyrinth tray with exchangeable boards; LP lock picking; MX Oskar's Cube (maze plates); OB closed box with ball and walls (Ob-Scertainer); PF Perfection (the spring throws the tray); PL gravity-pin puzzle box; SA Satisfiable Puzzle (Oskar van Deventer); SH shunting puzzle; SS Screwball Scramble; TI Tilt (ThinkFun); TM Turing Machine (board game with punched cards); jl Jacob's ladder; jq loom or music box with punched cards; kl lock with a key; sx push-button door lock.

**What the table shows.** (a) The column `hlp` is almost empty. Locks have hidden helpers that the user may forget, puzzles hardly do.
(b) Hinges and bending meet no switches, no moving frame, and no card outside a loom. (c) Exchangeable cards appear in few
puzzles. With a spring or an arrangement there are only objects (lock and key, loom), with a hinge nothing. (d) A rule of three is rare, and no example has it in a tilted tray or on a route.
(e) Empty triples whose three pairs are all filled: open + fixed + answer, spring + switches + route, card + weight + arrangement,
bend + weight + route, one-way + bend + loops (only a loom).

**Looked empty, but exists.** Any two of three buttons may stay down, never all three:
[Satisfiable Puzzle](https://i.materialise.com/forum/t/satisfiable-puzzle-by-oskar/3851) (ten buttons, seven ball chains).
A ring caught on jointed links: [US 1649054](https://patents.google.com/patent/US1649054). A ball that works gates itself:
[Switched Maze](https://www.shapeways.com/model/504723/switched-maze.html).

## Ten open combinations

The theorems give the map of positions and moves as a box of plates, rods and one latch. They do not give the hinge, the strip or
the spring of the sketches. That part is design work. Names are Lean theorems.

1. **The folding box** (frame + hinge). *Seen:* a ball is shut in a clear cube that folds like an infinity cube, and doors meet only in
   some folds. *Unused:* folding the frame is the move, and weight does the rest. *Theorem:* `every_puzzle_keeps_loops`, a machine keeps
   exactly the round trips of the puzzle it copies. *Closest:* [Infinity Cube with balls inside](https://www.printables.com/model/113510-infinity-cube-with-balls-inside)
   (balls sealed in, no goal), [Hinged Cubes](https://www.cs.brandeis.edu/~storer/JimPuzzles/ZPAGES/zzzHingedCubes.html) (no ball).
   *Searches:* infinity cube marble maze; hinged flexagon maze; patent foldable maze hinged cubes.
2. **Bend to sort** (frame + bend). *Seen:* coloured balls in the wrong order in a soft clear tube with side pockets. Bending makes
   the lowest point. *Unused:* bending steers weight towards an arrangement. *Theorem:* `OneLatch.every_puzzle`. *Closest:*
   [US 3989255](https://patents.justia.com/patent/3989255), one bean in a maze of flexible clear tubing, moved by shaking and turning.
   *Searches:* bend tube sort balls; squeeze maze beads colour order. US 3135512 (marble tube) could not be read.
3. **The sorting hourglass** (card + weight + arrangement). *Seen:* red and blue balls mixed in an hourglass, and three cards with holes
   for its waist. Choose a card, turn it over. *Unused:* changing the card is the move. *Theorem:* `OneLatch.every_puzzle`, with the
   card as part of the position. *Closest:* [US 574158](https://patents.google.com/patent/US574158) (tilt coloured balls into their holes, no card),
   [SortAgain](https://www.growingtreetoys.com/collections/all/products/fat-brain-toys-sort-again) (the toy sorts by itself).
   *Searches:* hourglass sort balls plates; perforated card marbles patent; stacked sieves logic game; two chambers grid invert.
4. **The river that says no** (rule of three, enforced). *Seen:* farmer, wolf, goat and cabbage in slots on one bank. A wrong crossing is
   blocked. *Unused:* the wood keeps the rule, not the player. *Theorem:* the rule about farmer, wolf and goat can't be made from
   rules about two parts (`shown_closed`, applied by a short computation, not in Lean), rules about three are enough (`one_box`, `machine_box`). *Closest:* La Chevre et le Chou, about 1885,
   on [this page](https://robspuzzlepage.com/logic.htm), which mentions no mechanism. *Searches:* wolf goat cabbage mechanism; fox goose corn patent.
5. **Which twin is broken?** (nothing hidden + fixed + answer). *Seen:* two open puzzles that look almost alike. One can be solved, one
   can't. Which? *Unused:* the goal is a judgement with a reason. *Theorem:* `goals_alike`, a box has a solution exactly when its puzzle
   has one. *Closest:* the [14-15 puzzle](https://en.wikipedia.org/wiki/15_puzzle), impossible, posed with a prize, and
   [RATE YOUR MIND](https://www.math.uni-bielefeld.de/~ringel/puzzle/impossible2.pdf), its solvable look-alike. Nobody asks which.
   *Searches:* pair of sliding puzzles, one impossible; which one is impossible. This hole is narrow.
6. **The wind-up mouse** (spring + switches + route). *Seen:* a clockwork mouse, cheese and a few gates. Set the gates, let go.
   *Unused:* the spring makes every move, and one winding is the limit. *Theorem:* `latch_plays`, switches rest during play and lengths are
   exact. *Closest:* [Mouse Master Maze](https://hammacher.com/product/mouse-master-maze-raceway) (battery, programmed mice, no gates named).
   *Searches:* wind-up mouse gates; clockwork car switches patent; spring moves the traveller.
7. **Fold the key** (card + hinge). *Seen:* a ball behind a slot, and a strip with creases that is too long. Fold it and push it in.
   *Unused:* one card is many cards. *Theorem:* `one_latch`, one box becomes every puzzle of its size by its setting. *Closest:*
   [Ivan's Hinge](https://www.majorfun.com/ivans-hinge/) (fold a loop into the shape on a card, no lock). *Searches:* folding key puzzle;
   hinged key segments; origami key lock.
8. **Popper maze** (switches + bend). *Seen:* a steel ball between a clear lid and a sheet of rubber domes. A dome that is up blocks
   this side, pushed through it blocks the other side. *Unused:* bent skin as switches on two faces at once. *Theorem:* `one_box`.
   *Closest:* Switched Maze (above). *Searches:* pop it marble maze (phone games named Pop It Maze came up, not read); two-sided dome maze patent;
   bistable marble track.
9. **Two hold the door** (rule of three + frame). *Seen:* three balls in a tray, and a seesaw gate that stays open only while any two lie on it.
   *Unused:* balls have to help each other. *Theorem:* `shown_closed`, "open only with two of three" can't be made from rules
   about two parts (same computation). *Closest:* [US 1029016](https://patents.google.com/patent/US1029016), the third of three balls passes a fixed narrow gate between
   the two others. No part moves. *Searches:* two balls gate; pressure plate ball maze; one ball holds a door. US 718843 and US 5732945
   came up and could not be read.
10. **The tied-up ball** (one-way + bend + loops). *Seen:* a ball in three closed straps with catches. Each strap runs only forward.
   *Unused:* flexible parts with a one-way catch, and going too far means going all the way round. *Theorem:* `one_way_needed`,
   sliding solids alone never give a one-way move. *Closest:* no puzzle found. The part itself is the
   [cable tie](https://en.wikipedia.org/wiki/Zip_tie) with a release tab. The page names no puzzle. *Searches:*
   cable tie puzzle; ratchet straps free the ball.

**Strongest three.** 4 (the theorem says why it must be three), 3 and 8 (first move and goal are clear at once). Weakest: 5 and 10.

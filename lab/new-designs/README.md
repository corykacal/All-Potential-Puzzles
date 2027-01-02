# Puzzle sketches from combined theories

Twenty-four sketches of printable puzzles. Each one joins two results about moving parts. **Nothing here is finished.** No part has been printed, nobody has played or judged any of them, and only Shy Turtle has a record of a web search for similar puzzles. Search before you call any of them unusual.

![The sketches with both states drawn](overview.png)

**How to read this page**

- *Rerun* means the solver in the folder was run again when this page was written and gave these numbers. *Noted* means the number comes from a saved note or search log.
- A *move* is one slide, turn or pull of any length unless the text says otherwise. *Careless* is the middle number of moves that random play needs.
- Theory names such as `OneLatch` can be looked up with `python -B lab/find.py NAME` or `python -B lab/index.py NAME` from the top of the repository.

**Where to start:** Gulp, Penguin, Ruby Skull, Waking Eye and Shy Turtle have the clearest goals and working solvers. That order is one reader's opinion from the pictures. Show the pictures without words to fresh eyes first, as in [the guide](../../guides/finding_good_puzzles.md), and build nothing that scores below 6.

## Complete sketch

One item has pictures, a solver, a contact test and a note with sources.

| Folder | Goal | State | Next step |
|---|---|---|---|
| [shy-turtle](shy-turtle/note.md) | Get the turtle out of its shell | Four legs in four slot mazes leave together. Noted: 22 moves, 434 positions, no dead ends, careless 960. Joins the shared height law with parts that move only all at once | Judge the picture. Then test friction where two bars ride slanted slots, which is the main risk |

## Partial work

### Both pictures and a solver

| Folder | Goal | What is known | What is missing |
|---|---|---|---|
| [gulp](gulp/) | Feed six treasures to a chest with teeth and shut its jaw | Packing in which the box itself moves. Rerun: 211,610 ways to pack the treasures beside the tongue. In 242 the fangs fit once the jaw is shut. In exactly 1 the jaw can also swing shut, because a long fang cuts through a neighbouring cell on its way | The two fang counts come from `Box.fits` with the fangs in `sketch_it.py`, and `solve.py` does not print them yet. Easier fang sets, a real hinge, a web search |
| [penguin](penguin/) | Slide the heart down and the penguin stands up by itself | A sliding-block belly joined with balance. Rerun: 19 moves, 4,146 positions, no dead ends, careless 7,464, and 24 moves for the hard start. The weight is below the centre of the round foot in every solved position and above it in all others, so the toy is its own judge. Noted: the heart block needs about 72 g against 106 g of body, which the printed program now gives as 112 g | No web search. Check the tipping with a print. Blocks must not slide while it rolls |
| [ruby-skull](ruby-skull/) | Bring two rubies to the eyes of the skull | Two crossed bones are gates that the rubies push aside. Rerun: 20 moves, 597 positions, 378 shortest ways. Without the bones 10. 5,162 pushes checked against true outlines with no difference. **78 dead positions** | Remove the dead positions or show that they can be undone. How the lower pins are held |
| [waking-eye](waking-eye/) | Wake the dragon: open four lids in two layers | Nested shells joined with bars that block each other. Rerun: 20 pushes, 62 positions, no dead ends, careless 172. Always pushing something open never won in 500 games. Nine other lid pairs give 6 to 21 pushes | Most steps offer one useful choice, so it may feel like a corridor. Curved lids are hard to print. Nothing comes out at the end |
| [snake-pit](snake-pit/note.md) | Take the gem from three snakes | Jointed snakes in seven touching ring grooves, pulled by head or tail. Noted: 28 pulls, 7,406 positions | `solve.py` has the rule but lost its last part, so it prints nothing. Add a main section. Holding the links in the grooves |
| [two-hearts-wall](two-hearts-wall/) | Two people free a heart from a wall | Every bolt has a blade on each side, and each player sees only one side. Rerun: three boards of 17, 16 and 14 moves, 278, 126 and 136 positions. With the contacts of one side only, 2 to 7 moves. Most stopped pushes can be seen from just one side | Looks like a machine part. Needs a warmer object |
| [cat-and-dog](cat-and-dog/) | Put the cat and the dog back together | Two floors of slices. Outlines decide who may stand over whom. Rerun: starts of 22 to 34 moves, 604,224 positions, longest 50, usually one good move in four to eight | Close to known shunting puzzles. Long and strict, so look for shorter starts |
| [cat-down](cat-down/) | Get the cat out of the tree to its milk | The cat walks paw over paw and must land the right way up. Rerun: 20 steps, 75 places, 6 dead ends, careless about 425. Without the grass it needs 10, so landing upright is the puzzle | With gaps of 0.1 or 0.2 mm the cat cannot get down. Find a board that works at every printable gap |
| [dragon-vase](dragon-vase/) | Mend the vase and wind the dragon round it | Six shards slide in along leaning joints. Rerun: 3 ways to fill the wall, 2 can be built, and only 1 leaves the dragon's road whole | Nearly every wrong first step is a dead end (181 of 191 positions), so it is trial and error. Needs fewer shards or clearer hints |

### One picture pair, and a solver that is not joined to it

| Folder | Goal | What is known | What is missing |
|---|---|---|---|
| [iron-hand](iron-hand/) | Free the sword from the fist | Four fingers on one axle share one gap. Rerun from `draft/v3.py`: 10 moves until the fingers are off the sword, 2,320 positions. The first plan was rock, paper, scissors on the same hand with legs of 15, 12 and 11 moves | The winning rule for the sword is not in `solve.py`. Finish `check.py` |
| [elephant-walk](elephant-walk/) | Lead the elephants over the river, trunk to tail | All slide together when the board is tipped. Trunks hook tails. Noted: boards of 13 and 18 tilts, but 6 or 8 when a player stops a slide halfway | That shortcut. The picture uses an early board. A guide for the hooks |
| [dragon-egg](dragon-egg/) | Fold the dragon so that its egg closes | A chain of seven stiff parts. Noted: one search found 16 folds with a single way to close. Most others allow 4 to 8 | In the picture the leg and a wing stick through the shell. Redraw with the searched shape |
| [kraken](kraken/) | Sail the ship out of the kraken's arms | Five arcs turn on crossing circles and pass under each other's arches. Rerun: 13 slides, 3,120 positions, careless 492, unchanged with parts 0.8 mm fatter or thinner | The arms look like loose sausages and the sea floor is busy. Redraw it. The latest drawing is `draft.png` |

### Solver or search, and rough drafts only

| Folder | Goal | What is known | What is missing |
|---|---|---|---|
| [cuckoo](cuckoo/) | Bring the hand to twelve and the cuckoo comes out | One ratchet, released only by the pendulum, and two weights that reach into the dial (`OneLatch`). Rerun: 24 pushes, 110 positions, no dead ends, careless 3,558. Without the release it cannot be solved | **With the true outlines and free stops the program finds no solution**, and with 0.4 mm of play it finds one of 18. Repair the sizes before drawing |
| [bone-grip](bone-grip/) | Open the skeleton hand and take the ruby | One turning cuff with studs and four fingers that drag their neighbours. Noted: 21 strokes, 1,685 positions | **Stopping between clicks cuts 21 strokes to between 7 and 16**, so it needs firm clicks or other studs |
| [claw-cup](claw-cup/) | Open five claws and lift the lid off the egg | Belts that run round and round a cup and can go the long way. Rerun: 21 moves, 666 positions, no dead ends, careless 907. Claws that only ever open never win in 200 games | The final shape. Drafts as an egg, a turtle and a cake are in `scratch/` |
| [dragon-ring](dragon-ring/) | Free the egg that five dragons guard | Curved dragons on posts block each other by their own outlines. Noted: random searches reached 19 turns | Turns in the search are steps of 15 degrees. Check it with free turning |
| [egg-dragon](egg-dragon/) | Get the dragon that is wound round the egg off its lid | A long chain in branching grooves whose own tail shuts its path. Noted: about 7 to 12 changes of direction | A layout on a round egg that can be printed. Try it flat first |
| [volcano](volcano/) | Let three flames out of the volcano | Climbers that must always stand at one height (`height_bounds.md`). Noted: up to 30 pushes with 8 changes between up and down, 304 positions | `sketch_it.py` needs a file `board.py` that was never written. Copy a board from `work/runs.txt` |
| [piggy-bank](piggy-bank/) | Shake the coin out of the pig | Weights that fall and lock each other as you turn the pig. Noted: 13 turns, 171 positions, no dead ends, random turning wins in 60 turns about 2% of the time | The coin only falls out by a fixed order of turns. Check that each fall ends in one place at any speed |
| [kissing-cats](kissing-cats/) | Turn two cats until their heart is whole | Heads, arms and tails catch each other. Rerun from `draft/chk.py`: 14 to 22 turns at gaps of 0.2 and 0.6 mm, also with finer steps | With a gap of 1 mm the starting position is no longer possible, so clearance is tight. A charming picture, worth judging early |
| [curled-arms](curled-arms/) | Pull the ship, or two stags, free of curled arms | Rigid curls that turn round a mast. Many searches, saved as `.pkl` files | No board was chosen. Kraken is the better form of the idea |
| [ship-in-bottle](ship-in-bottle/) | Get the tall ship into the bottle | Masts that fold and touch only their neighbours. Noted: 11 to 16 moves with three or four masts | Notes give two counts for each board, because whole swings and half swings differ. Masts must click |

## Ideas that were dropped, and why

- **A bud of petals that hook each other.** With free turning the deepest of 455 random shapes needed 5 moves.
- **Dragon's eye with six scales, pufferfish, sun with rays.** Every part can be set alone, so nothing has to be planned.
- **Crocodile on a ratchet.** The jaw opens in one straight run. The draft is in `cuckoo/drafts/`.
- **Anchor held by a kraken on a ratchet.** The arms float in the draft, and the goal was clearer with a ship.
- **Duck that becomes a rabbit, owl of turning leaves.** The drafts in `kissing-cats/draft/` do not read at a glance.
- **Goose that lays a golden egg, round doll that gets up.** The pig and the penguin do the same more clearly. Drafts in `piggy-bank/tmp/`.
- **Two stags with locked antlers.** Nobody would know that the antlers turn.
- More in [the ideas around the turtle](shy-turtle/ideas.md) and in [66 pairs of results](penguin/pairs.md), which marks the pairs that no known puzzle came to mind for. Two of them stand in reserve there: a backbone that straightens joint by joint, and a dragon in pieces on a loop of track.

## Lessons

- **Test half-way stops early.** Bone Grip, Cuckoo and Elephant Walk were deep on a grid and shallow or broken once parts could stop anywhere.
- **Let the object judge the win.** The penguin stands up and the jaw shuts. Neither needs a word of explanation.
- **A box that moves makes packing deep at no cost.** One long fang turned 242 good packings into 1.
- **Measure how the obvious greedy play does.** In Waking Eye and Claw Cup it never wins, which shows that the steps back are needed.
- **Few wrong turns that can be undone beat many that cannot.** The vase has a fine goal and fails here.

## Files

`kit/sketch.py` has the shapes, drawing, contact tests and full search used everywhere, and `kit/demo.py` shows how to use it. It needs Python with numpy, shapely, manifold3d and Pillow, and gcc for the drawing program, which it compiles the first time. Run `solve.py` and `sketch_it.py` from their own folder. Folders named `work`, `tmp`, `draft`, `drafts`, `scratch` and `lab` hold searches and early drafts as they were left. Some of those scripts expect compiled helpers, so compile the `.c` or `.cpp` file next to them first. Some also read files in `/tmp` that no longer exist.

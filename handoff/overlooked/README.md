# Lean proofs, corrections and checks that wait to be filed

**Thirteen Lean files, a one-command build for all proofs, changes to 122 entries of the literature index and several notes wait here for their place in the library.** Everything fits main at ab5f3d7. Nothing here has been printed or played by hand.

Each folder mirrors the repository, so `bars/proofs/X.lean` belongs in `proofs/X.lean`. All changes to existing files are together in [merged.patch](merged.patch). It replaces the older patches in `raw/old_patches/`.

## File everything in one step

From the top of the repository:

~~~sh
H=handoff/overlooked
for d in written1 written2 kinds safemoves bars force holes latch algorithms cites1 leanproj tests; do
  for s in proofs lab research index guides; do [ -d $H/$d/$s ] && cp -r $H/$d/$s .; done
done
cp $H/leanproj/lakefile.lean $H/leanproj/lean-toolchain $H/leanproj/lake-manifest.json .
git apply --3way $H/merged.patch
python3 -B lab/index.py --check
python3 -B lab/catalog.py --check
python3 -B lab/open_questions.py --check
python3 -B lab/citations.py --check
~~~

The three other checks pass afterwards. `lab/catalog.py --check` stops at `puzzles/landslide_reset.md`, and it does so on main without this folder too. That note needs a row in `research/README.md`. With such a row the check passes.

To file one item only, copy its folder and take its rows from its `INTEGRATE.md`. The `index/` rows of `force`, `holes`, `latch` and `algorithms` are only in `merged.patch`.

## What each status means here

- **Lean-accepted:** Lean 4.12 compiled the file without `sorry`. The theorems use nothing beyond `propext`, `Quot.sound` and `Classical.choice`. All thirteen files were compiled again on January 2, 2027, together with the whole library.
- **Written proof:** an argument on paper without a second reading.
- **Computed:** a program found it, and its test passes.
- **Draft:** a text or program that still lacks a part named below.

## Finished

| Folder | What it says | Status | Next step |
|---|---|---|---|
| `written1` | `ButtonColors.lean`: the fewest slots of each color for reversible buttons that show a given rule for H presses, all least at once. `PocketCube.lean`: every finite graph is the map of moves of three joined rods in three flat mazes, each in one piece | Lean-accepted. Both cover their whole claim (`delay_colors`, `whole_faces`) | File. `INTEGRATE.md` ranks 15 more written proofs to put into Lean |
| `written2` | `ClawRing.lean`: a solvable ring of K claws needs at most K-2 changes of direction, and some need that many. `NestedTracks.lean`: the exact length of the shortest escape in a family of nested tracks | Lean-accepted. They cover `claw_ring` and `nested` | File. `INTEGRATE.md` ranks 15 more candidates, some of them finished since in `open-questions/written-to-lean` |
| `kinds` | `TakeOrders.lean`: in a box of plain loose parts, a part that is off never has to go back in, no order of taking off is a trap, and the possible orders are exactly the finite antimatroids | Lean-accepted. The cabinet that shows the last part has no solid shape yet | File next to the two files `TakeApart.lean` from `open-questions/`, or join them. `INTEGRATE.md` compares them |
| `safemoves` | `TwoDecks.lean`: every machine of bars with rules between pairs can be rebuilt as two decks of crossing bars, with m moves becoming 3m. `two_decks.py` builds the decks. `greedy_warning.py` reads a list of contacts and warns if careless play always wins | Theorem Lean-accepted, programs computed. The solid layout, the shape of the space of positions and the hardness are written proofs | A second reading of the three written parts |
| `bars` | `BarsTimesPlaces.lean`: bars that can be every puzzle with n named states need at least n places in all, and three bars with 6n+3 places are enough. `OneWayRing.lean`: no number of readings makes a filled ring of moves cheaper in one direction, but one dial does on an open ring | Lean-accepted. The step from walks to continuous motion is a written proof | File. Then join with `RulersAndLatch.lean` in `open-questions/written-to-lean`, which has the upper bound 24n. The two together hold both bounds of `bars_times_places` |
| `cites2` | The first 87 entries of `index/known.md` compared with the papers: 5 wrong, 5 without a condition, 28 that take less than the paper gives, 32 right | Read against the papers, in part through a digest. `INTEGRATE.md` names the weak points | Open the 17 papers that could not be opened |
| `leanproj` | `lake build` for all proofs, and a report of the axioms under every main theorem | Works. 669 theorems in 215 files. The first build took 8 minutes | Run it on every push |

The most useful correction in `cites2` is the entry `motion_gadgets`. Theorem 5.10 of that paper already says that one small gadget, the 2-toggle, simulates every finite reversible puzzle with one token.

## Partial work

| Folder | What is there | Status | What is missing |
|---|---|---|---|
| `force` | `push_force.md` and `PushForce.lean`: which pushes move a part against friction, when a whole box is free of jams, and how force grows through a row or tree of slopes. `push_force.py` computes single boxes | The theorems named in the note are Lean-accepted. Written proofs: the step from a mechanism to the formula, the lower bound for every turning angle, and section 6 | A second reading of the three written parts. A comparison with a printed part |
| `latch` | `PawlLatch.lean`: a one-way latch with ramp, play and half-way places plays every finite puzzle exactly when four sizes are right. `latch.js` writes one plate with five parts, 105 by 114 mm | Theorem Lean-accepted. The note is a draft. The drawing is checked in plan and at nominal size only, 5 of 5 tests pass. `model.js` has no test | Compare the drawing with the four sizes. Check the meshes in space with fatter and thinner parts. Look up earlier ratchets and springs. Print it |
| `algorithms` | Small machines of plates that count, keep an order, wait for a condition or compare two numbers. "At most 4 of 8" takes 8 parts in place of 3,675 in the general recipe. `SlackLine.lean`, `OrderLock.lean`, `ConditionLock.lean` | The three Lean files are accepted. The table of parts is computed. The note is a draft. The sorting machine is only searched, for up to four sliders | Shapes for the parts. A comparison with earlier mechanisms. Entries in `index/theorems.md` |
| `holes` | `untried_kinds.md`: twelve combinations of known ingredients for which no puzzle was found. The clearest one is a puzzle in which the object itself counts the moves. `puzzle_holes.py` lists what follows from the theorems | Written from a limited search. "No earlier puzzle found" does not mean that none exists | Search shops, patents and puzzle databases for each of the twelve. Draw the best one and have it judged |
| `cites3` | The second half of `index/known.md`: 68 of 92 entries compared. 3 wrong, 7 too strong, 32 that take less than the paper gives, 26 right | Read against the papers, in part through a digest | 24 entries, and 3 added later. They are named in `INTEGRATE.md` |
| `cites1` | A table of the 715 papers cited by number, and a check that no note cites a paper without a row | 680 rows checked, 495 of them on the first page of the paper and the others by title or record. 6 wrong citations corrected | 35 rows, named in `INTEGRATE.md`. Web addresses without a number |
| `tests` | One command that runs every test in the repository, a print check of all finished puzzles, and repairs | The runner works. `unfinished/` holds one draft and one outdated file | See below |

What the tests found:

- **The Key Bunch on the website is behind the one in `lab/`.** It builds nothing for Expert seed 2749 and cuts keys that were never tried as a loose print. `tests/website/docs_fixes.patch` repairs it, and the test passes with it. It is not part of `merged.patch`.
- Flush Cube fails the shared print check: overhangs in the core and a strip 0.2 mm wide on plate X.
- Two tests of Drawers fail on main. `tests/INTEGRATE.md` has the details.

## Same name, same subject

- **Three files were called `TakeApart.lean`.** The one here is now `TakeOrders.lean`.
- **Two files were called `DirectedPrice.lean`.** The one here is now `OneWayRing.lean`. The claim `directed_price` belongs to the longer file in `open-questions/written-to-lean`.
- **Three more files treat a spring latch.** `SpringLatch.lean` and `PushLatch.lean` in `open-questions/other-motion` have an ideal spring. `FallingLatch.lean` in `proofs/` uses weight. `PawlLatch.lean` adds the ramp, the play and the exact sizes.
- **Corner contacts.** The version in `puzzle-motion-3/corner_contacts` is the one to keep.

## Older copies to delete from this folder

- `kinds/proofs/TakeApart.lean` and `bars/proofs/DirectedPrice.lean`, which have new names.
- `safemoves/proofs/CornerContacts.lean`, a second proof of the same theorem.
- `kinds/lab/puzzle_kinds.py` and `kinds/research/background/puzzle_kinds.csv`, an unfinished catalogue of puzzle kinds that will not be continued. `holes` takes its place.
- Every `changes.patch`. They are kept in `raw/old_patches/`.

## Raw output

`raw/` has the notes behind the citation checks, the axiom report, the results of all test runs and the older patches. Papers are not included.

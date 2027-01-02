# Two theorems on bars and prices, now in Lean

**The changes to existing files are now part of `../merged.patch`.** The older patch that this page calls `changes.patch` is kept as `../raw/old_patches/bars.patch`. It was made for an older commit.

**One file has a new name.** `OneWayRing.lean` was called `DirectedPrice.lean`. A longer file with that name in `open-questions/written-to-lean/proofs/` covers the claim `directed_price`, and its filing page changes that entry. So the merged patch leaves the entry `directed_price` alone and adds only `one_way_ring`. The changed lines of `directed_price` further down are out of date.

**The upper bound is done elsewhere.** `RulersAndLatch.lean` in the same folder proves 24n for every number of bars from 3 to 6n-1. This file has the lower bound. Together they cover the sizes in `bars_times_places`.

Both files compile with Lean 4.12 without `sorry`. Each theorem uses only `propext`, `Classical.choice` and `Quot.sound`. All rows below are in `changes.patch`, made against main at 2743f34.

## Files

| File | Status |
|---|---|
| `proofs/BarsTimesPlaces.lean` | Lean-accepted. Imports `UniversalPuzzle` and `SwitchCount` |
| `proofs/OneWayRing.lean` | Lean-accepted. Imports `ScalarMeter` |
| `changes.patch` | Rows and links for `index/lean.csv`, `index/theorems.md`, `index/plain_words.md`, `research/families.csv`, `research/README.md`, and one paragraph each in `research/bars/relay_bars.md` and `research/universal/one_dial.md` |

## What is settled

- `bars_times_places`, lower bound. All bars together need at least n places for the puzzles on n named states. This is sharper than the written form, where the longest bar is counted for every bar. Three bars with 6n + 3 places are enough, also in Lean.
- `directed_price`, and Theorem 3 of `one_dial.md` with its sharpness, for walks on a triangulated region.

## What is not

- The bound 24n for every number of bars, the cutting of bars, the machine with 4n + 7 places and the case of labels printed anew stay written proofs. So `bars_times_places` keeps the status `written`, and the new entry `places_per_state` is `lean`.
- The step from continuous motion to walks is not in Lean. So `directed_price` keeps the status `reviewed`, and the new entry `one_way_ring` is `lean`.
- `missing_moves_shape` and `clause_splitting` were not done. Clause splitting is already in `LoopsKept.lean` (`split_keeps_loops`) as far as loops go.
- The best constant for three bars is still open. No row of `research/open_questions.md` changes.
- No earlier source was found for the count of places in one short search. The form of the prices is known, see `weighted_distances` in `index/known.md`. So `index/known.md` gets no new row.

## To apply

~~~sh
cp handoff/overlooked/bars/proofs/*.lean proofs/
git apply -3 handoff/overlooked/bars/changes.patch
~~~

An earlier copy of `BarsTimesPlaces.lean` in `handoff/overlooked/bars/proofs/` on main is replaced by the file here.

## Rows for index/lean.csv

~~~text
BarsTimesPlaces,law places_needed bars_times_places few_bars three_bars_universal station corridor,Bars that can be every puzzle with n named states by a change of contacts have at least n places in all so bars times places of the longest bar is at least n; three bars with 6n+3 places in all are enough,UniversalPuzzle SwitchCount,M bound
OneWayRing,cost_split four_round_trips square_no_gauge two_gauges there_and_back no_one_way_ring filled_ring open_ring,One reading with different prices up and down gives a symmetric distance plus a potential difference; it cannot price a filled square and no readings or dials make a filled ring one-way; one dial does it on an open ring,ScalarMeter,A- cost
~~~

## Entries for index/theorems.md

The first and the fourth part change existing entries. The patch shows the places.

~~~text
- where: research/universal/one_dial.md; research/universal/one_dial_review.md; proofs/OneWayRing.lean `cost_split` `four_round_trips` `square_no_gauge`
- limits: Lean checks the form with walks on a triangulated region. The limit is for the price of a round trip and needs a region without a hole.
- for: A- cost

### one_way_ring
- status: lean
- where: proofs/OneWayRing.lean `there_and_back` `no_one_way_ring` `filled_ring` `open_ring`; research/universal/one_dial.md
- says: No number of readings makes a ring of commands cheaper in one direction, whatever they charge for up and for down. Dials that go around cannot do it either when the ring is filled. On a ring of n states that stays open one dial that charges 1 forward and n-1 back shows the one-way distances exactly.
- limits: Walks on a triangulated region with whole prices. The step from continuous motion is written in the note.
### places_per_state
- status: lean
- where: proofs/BarsTimesPlaces.lean `places_needed` `bars_times_places` `law` `three_bars_universal`; research/bars/relay_bars.md
- says: Bars that can be every puzzle with n named states by a change of contacts have at least n places in all. So the number of bars times the places of the longest bar is at least n. There are at least as many pairs of places on different bars as pairs of states. Three bars with 3n, 3n and 3 places are enough, and their stations and corridors are exact.
- limits: For n at least 2. The way to read the state is fixed for all puzzles. Loops, parallel moves and the shape of the space of poses are not in Lean.
- for: M bound

- says: To play every graph on n named states the number of bars times the places of the longest bar is at least n (in Lean, `places_per_state`), and 24n suffices for every number of bars from 3 to 6n-1. Two bars give only planar puzzles and bars with two places give only contractible pieces. So do bars of any length when every contact blocks only a corner (`corner_contacts`).
~~~

## Rows for research/families.csv

~~~text
places_lean,As many places as states,../proofs/BarsTimesPlaces.lean,theorem places_needed,motion,bars with contacts between pairs and one fixed reading,change the contacts and slide one bar by one place,state named by the pose,play every graph on n named states,places of all bars together,lean,at least n places in all are needed and three bars with 6n+3 places are every simple graph with connected stations and one pose for each move,named states and no loops or parallel moves and no solid geometry,relay_law relay_rulers relay_bars rails_law
one_way_lean,One-way prices from readings and dials,../proofs/OneWayRing.lean,theorem filled_ring,motion,walks on a triangulated region with filled triangles,step along an edge,readings or dials with one price forward and one back,least price between two poses,total price,lean,one reading gives a symmetric distance plus a potential difference and no readings or dials make a filled ring one-way while one dial does on an open ring,whole prices and the step from continuous motion is not in Lean,single_meter potential arc_price
~~~

## Rows for research/README.md

~~~text
| How many bars and how much travel does a universal machine need? | [Long bars or many bars](bars/relay_bars.md) · [Checker](../lab/test_relay_bars.py) · [Lean](../proofs/BarsTimesPlaces.lean) |
| How many readings does an exact price need? | [One dial and two](universal/one_dial.md) · [Review](universal/one_dial_review.md) · [Lean for one-way prices](../proofs/OneWayRing.lean) |
~~~

## To check

~~~sh
python -B lab/check_station.py --only BarsTimesPlaces OneWayRing --quiet
python -B lab/index.py --check
python -B lab/catalog.py --check
~~~

`check_station.py` fails on `SwitchCount` alone at 2743f34, since its list `DEPS` does not name `UniversalPuzzle`. The patch in `handoff/overlooked/leanproj` adds that line. The two files here pass without it.

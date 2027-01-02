# What makes a puzzle fun, and hard in a good way

Research notes, one short guide and one checked set of definitions. The program that would measure our own puzzles has not been written, and no puzzle on the website has been measured.

Paths below are the places in the repository where each file belongs. This page belongs at `research/fun/README.md`.

## What is here

| File | What it holds | State |
| --- | --- | --- |
| `guides/fun_and_difficulty.md` | Twelve rules for designers, each marked by its kind of evidence | Draft, not tested with people |
| `research/fun/measures.md` | Ten numbers to compute from a puzzle's map of positions, with exact definitions | Definitions complete. Papers were read through automatic summaries. |
| `research/fun/measures_test.py` | Code for those definitions on small maps | Runs and passes: the six-state example, and rules 3, 4, 6 and 7 against a full listing of routes on 2,060 random maps. Rules 5, 8, 9 and 10 have no independent check. |
| `research/fun/people_like_solvers.md` | Three simulated players with short memories, as pseudocode | Draft. Only the overlook rate and planning depth come from fits to people, in another game. |
| `research/fun/difficulty_levels.md` | Easy, medium and hard from one design, for eight puzzles | Draft. Level settings are opinion, from solver counts on a few seeds. |
| `research/fun/solving_and_quitting.md` | Insight, getting stuck, persistence and breaks | Complete first version, with gaps listed in it |
| `research/fun/what_designers_say.md` | Coffin, van Deventer, and 978 entries in the Nob Yoshigahara competition | Partial. Only two designers were read first-hand. |
| `research/fun/what_buyers_say.md` | Sales, 24 shop reviews and 40 comments on printed puzzles | Partial. Small sample that leans towards happy buyers. |

Most sources were read as extracts from a page-reading tool. Check any number or quote against the source before using it elsewhere.

## Partial work

- **The measuring program is not written.** The plan is `lab/fun/measure.js`. It takes a start position, a move function and a goal test, prints the ten numbers, and runs the three simulated players. Begin from `measures_test.py`, which is in Python and handles small maps only. Before writing it, look for parts to reuse in `lab/engine/check.js` and `lab/manifest/search.js`.
- **The website puzzles are not tested.** Each needs a small adapter that exposes its positions and moves, and an honest sign of progress that a player can see.
- **Rules 6 and 7 can say nothing.** Tower of Hanoi and the 2 by 3 sliding board have no single step that every solution needs. The false-lead rule can also report leads 36 moves deep, so it may need tightening.
- **The simulated players are not saved as code.** They were tried on four small puzzles. Results change most with memory length, which is a guess.
- **Missing evidence.** One-star and two-star reviews, return rates, which kinds of puzzle win prizes, most designers' own words, frustration, Tower of Hanoi player models, and any study with printed puzzles. Each note lists the pages still to read.

## Next step

Write `lab/fun/measure.js` and run it on Sliders and Tilt first. Both already have solvers in `docs/`. Then see whether its ranking agrees with [the appeal scores](../puzzles/puzzle_ranking.md). Agreement would be weak evidence, because those scores come from language models looking at pictures. A trial with people comes after that.

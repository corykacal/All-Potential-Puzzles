# Loose crossed bars: tilt, turns and bending

**Question.** From `research/universal/crossbar_tolerance.md`: prove the tilt terms in space, decide whether the no-cheat bound is exact when bars turn, and turn the bending of pins and struts under a hard push into a loss of clearance.

The full text is `research/universal/crossbar_tilt.md` in this handoff. It is complete and not half-changed. All proofs worked out are in it.

## Best statements

- **lean** (`proofs/BarTilt.lean`, accepted, imports `OneBody`): a box of length L, width B, thickness t between planes t+s apart has (L-t)u+(B-t)v <= s, for the sines u of its nod and v of its roll. Also the two exact drift inequalities for a pin, the inequality behind "turning does not help", and no passing for motions in small steps.
- **written**: the drift of a pin in space, Theorem 2. Needs vertical walls along the whole guide of a lower bar (stop springs count as walls), a flat floor, a flat lid, stiff parts.
- **written**: in the plane, with guides that do not turn and no round home place, turning bars does not lower the limit p* = P/2-lambda-rho+(rho+r-2e)/sqrt 2 = 2.382 mm. The two conditions on sizes hold for Flush 2x2 with 3, 5, 7 stops and 3x3, 4x4 with 5. The older planar formula promises only 2.09 mm there.
- **computed**: when the lid turns with its real play, a cheat works from 2.356 mm. With rolled lower bars as well, from 2.333 mm. Proven safe up to 2.25 mm for the same bars.
- **computed**: cheat margins with proven tilt, stiff parts, error 0.1 mm: Flush 2x2 0.99 mm, Drawers 2x3 1.38 mm (better sizes: 0.99 and 1.16).
- **computed**, arithmetic only: at 100 N in PLA a pin with its foot gives 0.12 mm in Flush and 0.04 mm in Drawers. The worst curled maze wall gives 1.0 mm (long rims held) to 2.0 mm (rims free) in Flush. This uses up the margin.

## Errors found elsewhere

`lab/flush-drawers/theory/tolerance.py` assumes too little air above the bars.

- The lid of Drawers rises 0.35 mm, not 0.2 mm (measured on slices of the solids).
- Side errors on the sloped hooks add 2e to the rise. Two more surfaces can be off in height.
- An open upper drawer covers only 26.5 of 38 mm of the first lower drawer, which can then roll further.

Its margins still hold in nearly all rows, because the new proof is sharper elsewhere. Exception: Drawers with better sizes and error 0.2 mm, now 0.66, 0.67 and 0.81 mm (2x3, 3x3, 4x4) instead of 0.73, 0.73 and 0.83. Its sampling test uses the same air, so it could not notice.

## Literature

Pages were read through summaries, not in full.

- Venanzi, thesis, https://amsdottorato.unibo.it/id/eprint/5152/1/venanzi_stefano_tesi.pdf: play of a square slider with linearized small turns. No exact bound.
- PuzzleFlex, https://arxiv.org/abs/1906.08708: planar, linearized, no guarantee.
- Varava and others, https://arxiv.org/abs/2002.02715 (abstract only): path non-existence for one body by slices of orientation.
- Finger force: DiDomenico Astin 1999 (index poke 53 N men, 39 N women), Seo 2009 (sideways thumb push 96 N, spread 36). Links in the note.
- Stiffness: UltiMaker PLA and PETG data sheets, links in the note. Cowper's shear coefficient was used from memory of the formula. The paper was not read.

## What failed or is missing

- The gap from 2.25 to 2.34 mm is not closed. The proof adds the largest roll, nod and lid turn, and no pose has all at once. It also uses the farthest pin (R) where a pin that passes between two rows is at most (m-2)P/2 plus its drift from the middle line. This last gain is an **idea**, not worked into the proof.
- Drawers (first crossing 20 to 25 mm outside its guide) and round home places: exactness not decided.
- An early version of the random test had a wrong sign at the walls of the lower bars and seemed to refute the bound. With the sign corrected no pose exceeds it.
- The cheats with lid and roll were run in 400 steps per leg with floating point numbers, not exactly.
- Nothing was printed or pushed.

## Files

- `lab/crossbar_tilt.py`: all bounds, margins, cheat motions, beam formulas. Prints the tables.
- `lab/test_crossbar_tilt.py`: ten tests, all passed in the last run, about 15 seconds.
- `lab/crossbar_walls.py`, `lab/crossbar_walls.js`: flat stress calculation on the real mazes, and their outlines.
- `index_rows/crossbar-looseness.md`: text for the index files. Not run through the index checker.
- Files named `scratch*`, `dbg.py`, `rise.py`, `one.js`, `note_head.md` and `tables.txt` in this folder are trial runs and drafts. The files above replace them.

## Best next step

Give Theorems 2 and 3 a second independent reading, above all the lever A in the proof of Theorem 2.

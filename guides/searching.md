# Search the library

`lab/find.py` searches index entries, notes, Lean statements and programs. It
needs only Python. It brings its search file up to date on every run.
[AGENTS.md](../AGENTS.md#keep-the-library-in-order) says when a search is
required and lists the daily commands.

## More ways in

| Need | Command |
| --- | --- |
| How many entries exist for each topic and kind of result | `python -B lab/find.py --map` |
| Entries or programs with given tags | `python -B lab/find.py --tag hidden --tag lower` |
| A program that already does the job | `python -B lab/find.py --tag solver tilt tray` |
| The nearest neighbors of an entry | `python -B lab/find.py --like compact_topology` |
| Entries added or changed since a day | `python -B lab/find.py --since 2027-01-01` |
| Entries without questions and tags | `python -B lab/find.py --missing` |

## Questions and tags

[index/asked.csv](../index/asked.csv) has one row for each entry and described
program: its name, questions a newcomer might ask with ` | ` between them, and
tags. The questions help a search in everyday words find an entry written in
technical ones. Add a row with every new entry. Use words that the entry does
not use. `lab/find.py` lists the permitted tags near its top, and `--missing`
shows which rows are absent and which belong to entries that are gone.

## What was measured

Two sets of questions were written for the test: 160 queries, and 45 more in
everyday words. Half of the 160 were held out and not used to set the weights.
All of these questions, and those in `asked.csv`, were written by language
models, so people may see a smaller gain.

| Questions | Right entry | Words only | With questions and tags |
| --- | --- | --- | --- |
| 80 held out | first | 33 | 50 |
| 80 held out | in the first ten | 56 | 73 |
| 45 in everyday words | first | 6 | 17 |
| 45 in everyday words | in the first ten | 21 | 33 |

Eight realistic jobs were done once with the words-only search and once with
older tools. Search took 92 calls against 132, but used about 5% more tokens.
Blind graders preferred the search on four jobs and the older tools on two, and
called two ties, mostly by small margins. The version with questions and tags
has not had this trial.

Search by meaning with a small language model put 28 of the 45 in the first
ten. That is fewer than the written questions do, and it needs a model download.
It was not added.

## Partial

- Tags are a matter of judgment. Two independent taggings of the same 120
  entries often disagreed, and ten tags with poor agreement were dropped. Use
  tags to narrow a search. Do not use them to show that nothing exists.
- `--links` does not follow imports between programs or Lean files.
- `--read` takes one name at a time.
- Files in `handoff/` rank low, so a program that exists only there is easy to
  miss. `--in handoff` finds it.

**Next step:** run the eight-job trial on the present version, with tokens as
the measure. If tokens do not fall, try a smaller default `--limit`.

## Seen in the library and not checked

These were noticed while the questions were written. Nobody has confirmed
them. Check each against its source, correct it, and delete the line here.

- Possible errors: the number of blanks for a cycle in `blanks_needed`; the
  description of `FifthFlow`; the wording of the bound in `two_disc_jumbling`;
  the last sentence of `folded_maps` after `flat_foldings`; "nonpositively
  curved" where `cat0_planning` may need CAT(0); `three_position_hardness`
  against a newer result in `handoff/`; the cut-off `find` field of
  `sublevel_winding`.
- Possibly replaced by later entries: `surface_lift` by `surface_min`,
  `surface_min` by `surface_body` and `surface_twist`, `tilt_color` by
  `tilt_three`.
- Possibly one source twice: `tree_shadows` and `curve_shadows`;
  `cube_complexes_from_local_moves` and `state_complexes`.
- Open questions that may be answered: the optimal price of a universally
  compatible control (`price_apex`), hidden sliders for all short paths
  (`escape_gap`), the leading cost of odd torsion (`thread_bound`), finite
  graphs as a parameter test (`compact_probe`).
- Missing links or entries: `SlideBlind` outside `index/lean.csv`; the n-torus
  bound in `research/universal/one_dial_review.md`; `contact_chain` to the
  Crossbar puzzle; a README for `lab/loom`.
- Programs that look nearly the same: `power_line` and `power_tape`,
  `orbit_gate` and `signed_orbit`, `tilt_depth` and `tilt_space`, `delay_slots`
  and `delay_colors`; `roundhouse` and `roundhouse_goal`, `comeback` and
  `comeback_count` in `lab/engine/search/`; `rules.js` and `engine.js` in
  `lab/landslide/`. Files named `*_check.py` or `verify_*.py` are second
  solvers on purpose.

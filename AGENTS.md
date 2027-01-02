# Puzzle Model navigation

Run the project from the repository root. For research, pick a topic in
[`research/README.md`](research/README.md).
Read the relevant section rather than loading the whole notebook. To find a
claim, search names or headings with `rg -n '^## ' research`.
Keep the topic index in sync when adding or renaming research notes.

Look up related claims with `python -B lab/catalog.py <id> --related`.
Before publishing, check the latest work in adjacent models. When a new
result changes a claim, update its evidence, limits and links in
`research/families.csv`. Report counterexamples to the relevant authors.
Run `python -B lab/catalog.py --check` to verify the local index.

## Keep the library in order

[INDEX.md](INDEX.md) is the map. `lab/find.py` searches everything behind it:
index entries, notes, Lean statements and programs. It needs only Python.

**Searching first is required.** Before you start a proof, a search or a design,
and again before you record a result, run

```
python -B lab/find.py --new "the claim or idea in one sentence"
```

It shows the closest theorems, Lean files, claims, published results, failed
routes and open questions. Build on what it finds. Then read only what you need:

| Need | Command |
| --- | --- |
| Ranked passages on a question | `python -B lab/find.py how loose may the bars be` |
| The best passages in full, up to a size | add `--pack --budget 3000` |
| One section, entry, claim or Lean theorem | `--read research/bars/or_bars.md:40` or `--read compact_topology` |
| What a long note contains | `--outline research/universal/two_keys.md` |
| What a result rests on and what uses it | `--links compact_topology` |
| Every line with an exact phrase | `--exact "travel meter"` |
| What exists by topic, by tag, near an entry or since a day | `--map`, `--tag solver`, `--like compact_topology`, `--since 2027-01-01` |

Narrow with `--kind`, `--in research/bars`, `--step M` or `--status lean`. Do not
load `research/families.csv`, `index/known.md` or a whole long note to look for
something. If two searches in different words find nothing, treat it as new here.

**Before you work something out,** also do a quick web search
for an existing theorem. If one exists, read the paper, record it in
`index/known.md` with what it leaves open, and build on it. Prove only what is
new. Use a result marked `lean` without checking it again.

**Work is finished when the index knows about it.** In the same commit:

| You have | Record it in |
| --- | --- |
| A theorem for the universal goal | `index/theorems.md` |
| A Lean file | `index/lean.csv`, one row |
| Any other claim | `research/families.csv`, one row |
| A published result we use | `index/known.md` |
| A route that fails | `index/dead_ends.md` |
| Any new entry | `index/asked.csv`, one row of questions and tags ([how](guides/searching.md)) |
| A question you opened, answered or narrowed | `research/open_questions.md` |
| Work you leave unfinished | `research/open_questions.md`, with the next step |

**Every file has one place.**

| File | Place |
| --- | --- |
| Research note | `research/<area>/<name>.md`, linked from `research/README.md` |
| Earlier literature on a note | the same name with `_prior` |
| Second reading of a note | the same name with `_review` |
| Program and its test | `lab/<name>.py` and `lab/test_<name>.py`, or `lab/<tool>/` for a tool with many files |
| Lean proof | `proofs/<Name>.lean` |
| How-to guide | `guides/` |
| Results passed on for filing | `handoff/<name>/` with a README, for a short time |

- Use the areas that exist. Add one only when several notes fit nowhere else.
- Name notes in lower case with underscores. No two notes share a name.
- Add no Markdown files to the root. Keep no separate status, next-step or
  to-do pages. They go stale.
- To move a file, use `git mv`, then `python -B lab/index.py --relink`, then
  correct the paths in the index.
- Whoever takes over a `handoff/` folder files every piece, updates the index
  and deletes the folder in the same commit.
- Write each file for a reader who has only this repository. Say what is true
  and how it was checked. Leave out computers, accounts, chats, schedules and
  how the work was organized.

`python -B lab/index.py --check` tests the index, names and places. It must pass
before every push.

## Physical puzzle design

**Pick up and play comes first.** Use [Relay](https://corykacal.github.io/All-Potential-Puzzles/#relay)
as the benchmark. A trapped ring shows what can move, what to try and when
the player has won. Try a simpler physical form if a first-time player needs
a manual to understand the goal. Keep the challenge in finding the solution.

Read [Find a puzzle worth building](guides/finding_good_puzzles.md) before designing any puzzle, and add to it after each judging round.

- Require a **drop test** before calling a kit playable. Shuffle anonymous
  single-color solids, rotate and flip them, then reconstruct the start and
  recognize the win from the pieces and any challenge sheet. Verify against
  the solver. Report physical trials and player testing separately.
- If only the start, goal or rules change, keep one printable kit. Put the
  seed and both pictures on the challenge PDF. Keep playing surfaces free of
  instructions. Skip extra plastic when a glance at the goal picture works.
- Give every **How to play** section a **Print how to play** button, short
  numbered actions and graphics from the selected puzzle. Keep the solution
  separate. Verify the one-page handout in grayscale.
- Grade difficulty with measured solver results at a fixed size. Keep
  dimensions and tolerances in print settings. Follow the [engine guide](docs/AGENTS.md),
  [style guide](guides/workshop_style.md) and [reusable kit workflow](guides/workshop_kits.md).

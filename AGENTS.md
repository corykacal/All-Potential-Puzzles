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

## Physical puzzle design

**Pick up and play comes first.** Use [Relay](https://corykacal.github.io/All-Potential-Puzzles/#relay)
as the benchmark. A trapped ring shows what can move, what to try and when
the player has won. Try a simpler physical form if a first-time player needs
a manual to understand the goal. Keep the challenge in finding the solution.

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

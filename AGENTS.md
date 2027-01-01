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

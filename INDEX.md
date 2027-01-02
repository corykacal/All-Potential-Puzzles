# Where everything is

This page is the map of the theory. Read it first, then look up single entries. Nothing here needs to be read in full.

## How to look things up

Start with `python -B lab/find.py --new "your idea in one sentence"`. It ranks everything in the library, notes and programs included. [Search the library](guides/searching.md) shows how to go by topic, tag, date or neighbor. The index has its own search for single entries:

```
python -B lab/index.py loose distance            search everything, all words must match
python -B lab/index.py trapped                   everyday words work too
python -B lab/index.py --for M --kind theorem    theorems that serve one step
python -B lab/index.py --show compact_topology   one entry with its limits and files
python -B lab/index.py --lean UniversalPuzzle    exact Lean statements
```

| File | Holds |
|---|---|
| [index/theorems.md](index/theorems.md) | Results proved here that serve the universal theorem |
| [index/lean.csv](index/lean.csv) | Every Lean file, its main theorems and what they say |
| [index/known.md](index/known.md) | Published theorems we use, with what each leaves open |
| [index/dead_ends.md](index/dead_ends.md) | Routes that fail and what to use in their place |
| [index/plain_words.md](index/plain_words.md) | Everyday words for puzzle designers and the entries they lead to |
| [research/universal/subtheorems.md](research/universal/subtheorems.md) | The progress map: what the goal is made of, what is proved and what is missing |
| [research/open_questions.md](research/open_questions.md) | The only list of open questions and unfinished work |
| [research/families.csv](research/families.csv) | Every claim of the library, one row each |
| [research/README.md](research/README.md) | Every note by subject |

## The goal

**Universal manifestation.** One construction takes any finite abstract puzzle and builds a rigid mechanism for it. It provably keeps the legal positions, the space of solutions, the lengths of solutions and what the player can work out. It has positive tolerance and polynomial size. Where a part is impossible, the limit belongs to the theorem. [Levels](research/universal/levels.md) defines what "keeps" means.

| Step | Asks for | Stands today | Missing |
|---|---|---|---|
| M | A compact compiler into solid parts | [Sliding plates and rods](research/universal/plate_paths.md) keep the full clause complex and reversible graph classes. [Free turns](research/universal/plate_turns.md) preserve them from correct assembly at sufficiently small trims. [Inverse length](research/universal/plate_turn_bounds.md) rules out shortcuts | Full shape from a switch validity circuit alone at polynomial size. Quantitative bounds excluding new classes |
| A | One machine with every property | `one_machine_four` and `all_at_once` through dimension two, `one_body` for shape alone | Compact size, readings of the drafts |
| A- | Exact prices from few readings | `one_reading_fails`, `two_readings` | Nothing in the abstract statement |
| B | Hidden information | `opaque_box` with guided parts, `fiber_tracking`, `hidden_games` | Loose parts |
| C | Travel meters | `no_fixed_meters` | The sharp number |
| D | Departure on time from every hidden pose | `departure_all_dimensions`, `departure_undecidable`, both reviewed | A bound on the number of movers |
| E | Exact distance with loose parts | `windowed_distance` | Raw travel with parts that turn freely |

No result joins all steps. [What the universal theorem still lacks](research/universal/subtheorems.md) lists the theorems the goal is made of, which ones are proved, and for each missing one its statement, its use and a first step. To finish, every intended play must lift to a motion, and every permitted motion must project to a legal play with the promised readings, prices and reset. Friction, force, assembly and physical trials are separate.

Other codes: `O` what is observed, `T` tolerance, `cost` prices and shortest counts, `word` readings of a sequence, `limit` impossibility or undecidability, `bound` extremal counts, `example` a case worth knowing.

## How far to trust an entry

| Status | Means |
|---|---|
| `lean` | The named theorem is checked by Lean. Use it without checking again |
| `reviewed` | A written proof passed a second independent reading, with any repair recorded |
| `written` | A complete written proof with no second reading |
| `draft` | A written argument whose reading is unfinished or that rests on an unconfirmed step |
| `computed` | A finite search with a checker. It says nothing beyond its range |

## Folders

| Place | Holds |
|---|---|
| `research/<area>/` | Notes by subject: `universal`, `bars`, `departure`, `spaces`, `travel`, `gates`, `words`, `boards`, `tilt`, `observation`, `tracks`, `puzzles`, `background` |
| `proofs/` | Lean files |
| `lab/` | Checkers and searches |
| `audit/` | Second readings of catalog claims and [what the Lean files cover](audit/lean_coverage.md) |
| `guides/`, `docs/`, `maker/`, `classics/` | How-to guides, the website, printable kits and classic puzzles |
| `handoff/` | Results waiting to be filed |

## Adding to the index

Copy the form of a neighboring entry: `### name`, then one line per field. Theorems need `status`, `where`, `says` and `for`. Add `limits` and `needs` when they matter. Every Lean file needs a row in `lean.csv`. If the result helps someone design a puzzle, add its id to a line in [plain_words.md](index/plain_words.md). Then run `python -B lab/index.py --check`. The rules for files and names are in [AGENTS.md](AGENTS.md).

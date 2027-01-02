# Which rows should a referee mark?

For the ten-core [Counterweight](../puzzles/overlays.md) sheets, mark **rows 3, 12, 13 and 20**. They are the spokes to A and J and ring rows AB and HI. On each completed crossing report its coarse type and whether the row carries a mark. Keep that same reader when swapping sheets. A referee can now judge every completed play correctly. **This is the unique minimum set of numbered rows.**

The [executable](../../lab/sensors.py) finds the markings and checks a proposed set. The [regressions](../../lab/test_sensors.py) also count matching excursions independently. These results concern ideal readings of completed crossings. They leave reader construction, missed signals and player experience open.

## Reproduce the result

Use Python 3.10 or newer from the project root. No package installation or generated files are needed.

```powershell
python -B lab/sensors.py --example counterweight --layout rows --all-minima
python -B lab/sensors.py --example counterweight --layout rows --check 3 12 13 20
python -B lab/sensors.py --example counterweight --reader 2
python -B lab/sensors.py --example exchange --layout rows --all-minima
python -B lab/sensors.py --example exchange --layout directed --all-minima
python -B -m unittest lab.test_sensors
```

Each case allows walks on either sheet, including reversals, early exits and failed excursions. Start with zero credit. A legal lap goes from the hub to the first or last core station, takes the prescribed first ring edge, and continues without reversing to the first return. It must then use the same spoke back to the hub. Earn one credit per ring edge from the first anchor and spend one from the last. Stay within the clip range. Success requires at least one lap, zero final credit and an exit. The structural walk may continue after violating the mission, with failure recorded permanently. Every walk stops on its first visit to Goal.

| Sheets and clip | What counts as one site | Available sites | Minimum marks | Optimal sets |
|---|---|---:|---:|---:|
| 5+5 and 3+7, 0–9 | Numbered row | 20 | 4 | 1 |
| Same | Undirected endpoints | 23 | 4 | 1 |
| Same | Directed ring crossing | 36 | 4 | 2 |
| 5+3 and 3+5, 0–7 | Numbered row | 16 | 5 | 9 |
| Same | Undirected endpoints | 19 | 5 | 6 |
| Same | Directed ring crossing | 30 | 4 | 2 |

The layouts are `rows`, `undirected` and `directed` respectively. In every layout both directions of a spoke share a site. Gate and exit are always dark. Row labels follow the [ordered sheet construction](../../maker/rings.js). A row may change endpoints on exchanging sheets. Endpoint layouts instead share a site for the same endpoint label across sheets.

On the eight-core exchange, directional sensing saves one marked site. One optimum marks A and H spokes and directed crossings A→B and G→F. On the three-station spending ring the second edge of the legal lap is G→F. A reverse lap traverses the same row at the same time but goes F→G.

## A reader can outperform its original scoring rule

The earlier [binary reader](../puzzles/overlays.md#why-use-three-exceptions) complements the last j departure columns. The command `--reader J` tests the information in those reports on the ten-core sheets. It asks whether **any** scorer can classify all complete plays.

| j | Shortest equal-report pair with opposite verdicts |
|---:|---:|
| 0 | 16 |
| 1 | None |
| 2 | 64 |
| 3 | None |

At j = 1 the earlier scoring rule admits a false 38-crossing play. There is no legal play of that length on either sheet. A scorer can reject this record, and the product check establishes that every other observed record also has an unambiguous verdict. At j = 2 an actual 64-crossing collision prevents any exact scorer using those readings alone.

## How the proof works

Compose each structural state with the finite mission state. For a fixed assignment, run two copies from every ordered pair of possible starts. Synchronize transitions on both coarse label and bit. The first copy must be able to reach an accepting terminal, the second a rejecting terminal. Reverse reachability safely prunes states failing these tests. Breadth-first search finds a shortest equal-report pair that ends with opposite verdicts, or exhausts the finite product. If no such pair exists, the set of possible composite states after each observed prefix suffices for scoring at completion. This assumes complete plays, with no requirement to decide on an unfinished prefix.

Each conflicting pair imposes a necessary constraint on the next assignment. **At least one** aligned crossing must produce different bits. Equal site identifiers always give equal bits. An unavailable site is fixed at zero. The resulting disjunction of pairwise exclusive-or tests retains the alignment of the two plays. Adding a mark can undo a previously useful distinction.

Solve all accumulated constraints for a minimum number of marks. For a false constraint every satisfying extension must add a mark from its currently available sites. Branch on the first such selected site, excluding earlier ones in later branches. Disjoint required sets give an additive lower bound. Recheck every constraint after each choice. If the cheapest candidate passes the twin search, no smaller valid choice exists. Otherwise its witness adds a necessary constraint excluding that candidate. There are finitely many assignments. A null minimum denotes impossibility. `--all-minima` tests every assignment of optimal size, skipping candidates already ruled out by witnesses. This can be expensive. The twin graph alone may be quadratic in the composite state count, and site search is exponential in the worst case.

For an independent check, the tests enumerate all 6,196 ten-core row sets of size at most four. For each intended earn or spend signal, count matching structural excursions on each sheet by moving integer counts between stations. At the stated capacities both lap types occur in every successful block and their order is forced. Each intended excursion must have exactly one lift on its own sheet. At least one of the two excursion signals must be impossible on the other sheet. Otherwise one can substitute a false lap or reproduce the whole block in the wrong mechanism. The first intended lap lengths differ between sheets, so a cross-sheet reproduction is illegal. Only rows 3, 12, 13 and 20 pass these tests.

## Specify another finite world

Pass a JSON path to `python -B lab/sensors.py` or pipe JSON to `python -B lab/sensors.py -`. This minimal example has two possible taps. Only the first wins.

```json
{
  "start": ["s"], "terminal": ["t"],
  "edges": [["s", "tap", "good", "t", "A"], ["s", "tap", "bad", "t", null]],
  "mission": {
    "start": "open", "accept": ["win"],
    "delta": {
      "open": {"good": "win", "bad": "open"},
      "win": {"good": "win", "bad": "win"}
    }
  }
}
```

Each edge lists source, coarse label, mission event, destination and physical site. Use nonempty strings and reserve null for permanently dark sites. Reuse a site name to require one marking decision across different edges, directions or worlds. Terminal states have no outgoing edges. Supply a total deterministic mission table over all event names. The referee sees only the coarse label and bit on each edge. Multiple starts express hidden initial alternatives. To reveal a sheet, add a distinct public first label for that sheet.

Use `--check` alone for a blank reader or supply the marked site names after it. On failure, `accept` and `reject` list zero-based edge indices in traversal order. The output also gives their event strings, start states and shared record. Without `--check` the program minimizes the number of marked sites. This objective assumes one common binary channel. Separate sensors with independently readable outputs, active probes and bounded referee memory pose [different questions](sensor_bounds.md).

The built-in `selector` example accepts AC and BD among four two-step choices. Marking A and C suffices, while additionally marking B destroys the distinction. The seven-card `cards` example has no binary solution. Its `rewired` variant has minimum three. The tests compare all 128 subsets of the original cards against direct enumeration of site assignments.

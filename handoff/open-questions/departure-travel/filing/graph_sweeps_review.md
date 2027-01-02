# Filing for research/departure/graph_sweeps_review.md

Status: the verdicts on `research/departure/graph_sweeps.md` are a complete second reading. The disk theorem proved there is written (complete proof, no second reading). No Lean file and no row for index/lean.csv.

Files: `research/departure/graph_sweeps_review.md`, `lab/test_graph_sweeps_turn.py`. File together with `filing/graph_sweeps.md`.

## index/theorems.md

Under "## Departure", after `graph_sweeps`:

### one_disk_test
- status: written
- where: research/departure/graph_sweeps_review.md
- says: If a device over a finite complex follows every family of timed plays indexed by one closed k-disk, then the link of every face of codimension c at least two is min(k, c-2)-connected. So in dimension four a single square of parameters detects the whole section link test, while one-dimensional finite polyhedra detect only that links of codimension at least three are simply connected.
- limits: No second reading and nothing in Lean. Only existence of a device is compared. Sufficiency in dimensions above four keeps the PL hypotheses of the section theorem.
- for: D
- needs: graph_sweeps exit_links compact_probe section_extension

## research/families.csv

New row:

one_disk_test,One disk of parameters detects every link obstruction,departure/graph_sweeps_review.md,One disk is enough,motion,finite complex and one closed disk of parameters,follow timed paths continuously,compatible prescribed starts,characterize exact lifting on four-complexes with a contractible parameter space,parameter dimension,proof,a k-disk of parameters forces min(k and c-2)-connected links so one square suffices in dimension four,written without a second reading and existence of a device only,graph_sweeps compact_probe section_extension finite_lifts

## research/README.md

Row after the one for `graph_sweeps.md`:

| How few parameters detect every obstruction to a standard setup? | [Two, and one square of them is enough in dimension four](departure/graph_sweeps_review.md) |

## research/open_questions.md

No change beyond the row in `filing/graph_sweeps.md`.

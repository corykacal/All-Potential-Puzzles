> Provisional. Written by one author and not independently reviewed. Do not cite as settled.

# F. Evidence ladder for targets A to E

**Status: PARTIAL.** This is an inventory. None of the targets A to E is proved or refuted in the repository. Each has strong partial ingredients, almost all of them written proofs that nobody outside the project has reviewed.

The full table is `ladder.csv` (75 rows, columns target, ingredient, note, evidence_class, real_status, missing). Each ingredient starts with its catalogue id. Evidence class and note name are copied from `research/families.csv` by `build_ladder.py`. Rows named LIMIT-x are results that bound target x.

## 1. What the evidence labels mean

The catalogue has 949 rows, of which 727 say proof, 122 lean, 80 census, 12 proposal, 7 review and 1 open. I found two consistent facts when reading the notes.

- **"proof" means a written argument in a note.** It does not mean reviewed or machine checked. Many of these arguments use named external theorems and also rest on a chain of other notes.
- **"lean" means the discrete or abstract part only.** No Lean file proves that a geometric device realizes the abstract statement. The ladder rows I read say so themselves.

## 2. The ladder, target by target

### A. One machine with rules, solution space, exact distance and departure

| Needed property | Best ingredient | What it lacks |
| --- | --- | --- |
| Prescribed rules | `free_plate`, two loose movers, every family of finite partial injections | Extra pockets are allowed, so the solution space is not controlled |
| Exact distance | `free_plate`, clipped travel exactly 2(L-2)d | Only the minimum is controlled, for that device |
| Prescribed 2-complex | `four_captive`, four loose movers | Raw travel is not preserved and there are no command rules |
| Departure | `departure_pause`, with waits | Exact-time departure is impossible on a graph with a fork of valence 3 or more |
| Coupling | `universal_routes`, prices and a space for each route together with a chosen global type | Ideal face model or cabled linkage, not loose bodies, no common controller, no departure |

**What is proved.** Each property is proved separately. `universal_routes` is the only coupled statement I found in the notes I read, and it joins two of the four properties.

**What blocks it.** The word "exact" in departure has to go whenever the target has a fork. That is the repository's own theorem, `departure`. A can only ask for paused departure, and that theorem leaves hidden motion unpriced. A formulation must therefore say which travel is metered. The `sync_trap` theorem in `Puzzle.lean` also warns that two solvable projections do not make a synchronously coupled machine solvable.

**Weakest shared step.** `four_captive` and `gauge_exact` rest on `ray_hardware`, which rests on `loose_path`. An error in `loose_path` would remove the loose-body part of A and E together.

### B. One prescription from every hidden pose

For controls R^n x T^m with additive translations, `hidden_control.md` gives a full written proof. Let r be the reading on a connected open semialgebraic pose set with compact closure, onto a connected finite polyhedron K. A common command exists for every request exactly when all fibers are translates of one set by b(y), for a continuous b from K to a quotient G/H. One causal rule exists under the same condition. Nothing in Lean covers this.

Outside that case there are examples (`globe_control`) and a different theorem (`spine_control`). In `spine_control` the player chooses the hidden lift and knows it, so it does not settle B. Hard stops, contact feedback and general noncommuting controls are open in the note.

### C. A constant number of travel meters for every finite homotopy type

The upper bounds grow with the maximum face size h. The best general one is 2h(h-2)+5 for h at least 2 (`layer_axes`), which is eleven in dimension two. Nine readings suffice for every finitely presented fundamental group (`group_axes`), which is weaker than a homotopy type. Two meters realize all spheres and all simplex skeleta (`two_meter_sphere`).

`cup_rows` proves that a constant number of **additive nonnegative support rows** is impossible, because a d-torus needs at least floor(d/2)+1 of them. This does not refute C. `height_fibers` realizes every finite product of finite graphs, including every torus, with one meter in an unrestricted housing. C is open in both directions, and the repository says so. Any impossibility proof needs an invariant that a one-meter housing cannot produce. Cup length is not one.

### D. Exact departure in dimension five and up

Dimensions 0 to 3 are classified in `exit_links` and dimension 4 in `bridge_atlas`. With a continuous section, `section_links` covers every dimension, with one proviso. From dimension five on, it assumes that each 4-dimensional link without boundary ridges is a standard PL 4-sphere. Removing that proviso meets the open smooth and PL four-dimensional Poincare problem.

Without a section, `exit_frontier` gives necessary conditions in every dimension, including finite fundamental groups of links from codimension three. Sufficiency is unknown from dimension five. The repository's suggested first test is the cone on S^2 x S^2, which passes the necessary test and has no section.

**My inference, not a repository claim.** Closed PL 4-manifolds can have any finitely presented fundamental group, and finiteness of such a group is undecidable by Adian-Rabin. So the necessary condition is itself undecidable on 5-dimensional complexes. This does not show that departure is undecidable, because sufficiency is unknown. It does suggest that a dimension-five criterion need not come with an algorithm, unlike `bridge_decide` in dimension four.

### E. Loose parts, exact distance budgets and contractible components

There are three neighbouring theorems and none implies E.

1. `exact_lane` has exact distance budgets and contractible components, but needs ideal guides and fixed orientations.
2. `loose_path` has loose bodies and contractible components, but its budget counts alternating high and low excursions. The note says it does not control total variation.
3. `free_plate` has loose bodies and exact minimum distance, but says nothing about the number or shape of components at a budget.

**The missing lemma.** Contract one backtracking excursion of the loose device without increasing the total variation of the clipped marker at any time. The Lean theorem `PeakBudget.collapse` gives the corresponding statement for excursion counts only.

## 3. Results that bound any unified theory

| Bound | Claim | Real status |
| --- | --- | --- |
| Fork obstruction | `departure` | Written proof. Local obstruction in Lean under a cover hypothesis. The note says pending review |
| Local link conditions in every dimension | `exit_frontier` | Written proof, necessary only |
| Tame paths are not enough | `exit_torus` | Written proof of one example |
| Undecidable contractibility, one fixed housing | `loop_word` | Reduction from Novikov-Boone, unbounded loop length |
| Undecidable contractibility, four loose movers | `four_bodies` | Same source. Says nothing about reachability |
| Undecidable minimum number of limits | `diagram_word` | Same source. Lean covers the four-setting comparison only |
| Undecidable comparison of designs | `two_passages`, `two_integer`, `price_boundary`, `two_prior` | Written machine reductions. I did not audit these proofs |
| PSPACE-complete trace width, NP-complete chain comparison | `trace_price`, `chain_order` | Written reductions, not audited |
| Continuous menus impossible with finitely many sliders | `slider_menu`, `slider_pause` | Written countability arguments |
| One definable design has finitely many solution types | `smooth_limit` | External o-minimality theorems |
| Torus bound for additive rows | `cup_rows`, `aspherical_rows` | Written proof in the additive support model only |
| Memory for hidden play | `late`, `drift` | Short written proofs of discrete examples |
| No finite device for all parameter dimensions | `family_price` | Written proof at a boundary ridge |

A unified theorem can therefore prescribe solution spaces, but it cannot come with a general algorithm that compares designs or decides contractibility of loops.

## 4. Where the label and the note disagree

1. **`departure` says proof.** The note says "The full geometric classification is a written proof pending review". `research/open_questions.md` says a written proof pending review counts as a proposed solution. The label says more than the note.
2. **`torsion_small` says proof.** Its own result text and `third_row.md` call it a candidate proof pending further review and a priority check. The label says more than the note. It is not an ingredient of A to E.
3. **The common command theorem has no row.** The `hidden_control` row covers only the repeatability price. The theorem that target B extends is missing from the catalogue.
4. **`cone_endpoints` has a stale limit.** It says several cavities remain open. `bridge_tip` covers every four-dimensional cone.
5. **`synthesis.md` adds no proved ingredient.** Its `choices` row is a finite census, and its later sections are a proposed workflow.

I found no ladder row labelled lean whose statement goes beyond its stated limits. I read the headline theorem statements, not every lemma.

## 5. What was machine checked

**Lean 4.12.0.** Command `python3 -I /home/user/unified/F/lean_audit.py <lean> "<Puzzle Model root>"`. It recompiles each file and prints the axioms of every theorem listed in `lab/check_station.py`. Twenty files passed, with every listed theorem compiled and no `sorryAx` or custom axiom. Only `propext`, `Classical.choice` and `Quot.sound` appear. A text search found no sorry, axiom declaration or native_decide. The files are AxisGraph, BranchSlots, Departure, ForkBound, ForkGap, FourSettings, LaneDecoder, MeterProduct, PanelRanks, PeakBudget, PeakCharge, PeakPath, PeakRecovery, RoofGates, SectionLinks, SharedPrecision, ShellLift, SignedReturn, SurfaceCore and UniversalPanel. `Puzzle.lean` compiled, but its axioms were not queried.

Not audited are FaceLift, Interfaces, Lifting and StableRows, which I had but did not check, and every Lean file I did not copy, including SpineTravel.

**Numerical tests.** Nine passed when run as `python3 -B lab/<name>.py`. They are test_departure, test_hidden_control, test_section_links, test_exit_links, test_bridge_atlas, test_fewer_selectors, test_four_bodies, test_ray_hardware and test_lane_plate. They check formulas and small examples, such as three complexes for `four_captive`. They do not check the theorems.

Three did not run because my partial copy lacks the modules `face_atlas` and `face_meters`. They are test_universal_realization, test_universal_layers and test_universal_axes. This is not a failure of the repository.

**The ladder.** `build_ladder.py` checks that every id exists in the catalogue, no cell is empty and no id repeats within a target.

## 6. Nearest published universality theorems

**Kapovich and Millson, with King, on linkages.** For every compact smooth manifold M, some planar linkage has a moduli space diffeomorphic to finitely many copies of M ([arXiv math/9803150](https://arxiv.org/abs/math/9803150)). King extends this to cabled linkages and compact quasialgebraic sets ([arXiv math/9811138](https://arxiv.org/abs/math/9811138)), and the repository uses King's theorem directly. The published results give a much finer equivalence than the repository, which claims only homotopy type. The repository adds a fixed number of loose rigid bodies with clearance, and separately command words, metered distance and departure, which these theorems do not address.

**Jordan and Steiner, configuration spaces of mechanical linkages.** Every compact real algebraic variety is homeomorphic to a union of components of a linkage's configuration space ([DCG 22, 1999](https://www.doi.org/10.1007/PL00009462)). The repository's `four_captive` instead controls the whole captive space of four loose movers, up to deformation and only for complexes of dimension at most two. Its facet count and precision are unbounded, so "four" is a count of bodies, not of complexity.

**Hearn and Demaine, nondeterministic constraint logic.** Deciding whether a sequence of legal edge reversals reaches a goal is PSPACE-complete, even for planar graphs, and this transfers to sliding-block puzzles ([arXiv cs/0205005](https://arxiv.org/abs/cs/0205005)). The later gadget framework classifies some motion gadgets by complexity ([arXiv 1806.03539](https://arxiv.org/pdf/1806.03539.pdf)). Both concern reachability at growing size. The repository's rule theorem gives exact distances and a common controller path for a given finite rule table, and makes no new reachability-hardness claim there.

**Also close to C.** Ziemianski shows that every finite simplicial complex is a component of an execution space of a PV-program ([arXiv 1502.04498](https://arxiv.org/pdf/1502.04498)). Those are directed paths in a cubical model whose size grows. The repository's model allows reversals in a three-dimensional housing and counts travel limits.

For B, I found no published theorem close to the common command criterion, but I searched only briefly and read none of the sensorless planning papers that came up. This is not evidence of priority. The repository claims none.

## 7. What remains, and limits of this inventory

- I read the main notes for A to E. I did not verify the written proofs line by line, so "full written proof" means the note contains a complete argument, not that I confirm it.
- For the undecidable comparison and complexity rows I read the statements and parts of the notes only. Parts of `universal.md`, `universal_realization.md`, `universal_interfaces.md` and `universal_limits.md` were also read only in part, as were several supporting notes in the ladder. The list of ingredients may therefore miss some.
- The most useful review target is `loose_path`, then `ray_hardware`, because A and E both stand on them.
- The smallest missing mathematical step is the distance-controlled contraction in E.

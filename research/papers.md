# Which results merit a paper?

This is a submission shortlist, grouped by the question each paper would answer. Each link leads to a proposed theorem or a necessary companion result. The ranking is editorial. Historical priority, correctness of the unformalized arguments and fit for a venue remain open to independent review. A proof about ideal motion carries no claim of a successful build or player trial.

## Five papers to review first

1. **What can two reversible moves program?** [Finite lists](power_tape.md) and [all periodic tables](power_period.md) of permutations can be read with one formula. The two moves depend on the table. The answer acts on two copies and restores every auxiliary slot. [Lean](../proofs/TapeReadout.lean) verifies both schedules and preservation of signed equations. [A cyclic line](power_line.md) cuts storage to nearly linear for finite lists and gives an exact interference test. That refinement has a written proof.
2. **Which groups can be the entire output of that formula?** [Exact range](power_range.md) characterizes countable residually finite groups inside residually finite two-generator hosts. Every element of an infinite target can occur exactly once. The marked and continuous versions specify which lists are possible. The new question relative to the [earlier embedding theorems](power_range.md#prior-work-and-proof-boundaries) is exact enumeration by one formula. The entire discrete theorem is now [verified in Lean](../proofs/TapeEnumeration.lean). The continuous extension has a written proof. This is the first candidate for independent algebra review.
3. **How many repetitions are necessary?** In [prime-power groups](power_prime.md) with the specified addresses, exactly the positive multiples of the prime work universally. A matching bound gives the least possible maximum order among $X,Y,XY$ for a nonconstant table. [Single-pass obstructions](power_barrier.md) and [an alternating group construction](power_simple.md) delimit other regimes. The unrestricted one-pass problem remains open here.
4. **Can changing the starting solution change decidability?** [One housing](power_decide.md) has decidable based loop equations while comparisons with a moving base can encode every computably enumerable equivalence relation on designated probes. [Sharing one base](power_words.md) further constrains simultaneous comparisons. The algebraic checks in [Lean](../proofs/OrbitConjugacy.lean) cover part of the argument. Review the reduction and geometric realization separately.
5. **How much does fault tolerance cost?** [Rank-one moves](hand_spokes.md) that win despite any $k$ omissions contain $k+1$ position-disjoint winning subsequences. For clearing an invariant deviation space with reusable moves the exact price multiplier is $k+1$. Eight Cups separates skipped rounds from skipped pairs. Check the extraction theorem against prior work on finite-time consensus and products of projections.

## Other candidates, grouped by contribution

| Paper question | Main results and scope |
|---|---|
| How much memory does reversible play need? | [Exact finite-horizon costs](delay_colors.md), [self-inverse buttons](flip_colors.md), [worst-case permutations and extremizers](slot_peak.md) and [the reduced-word bound](flip_peak.md). The referee supplies the horizon. |
| Which equations can repeated scans express? | [Four-pass acceptance and equations](run_universal.md), [three-power probes](power_relations.md) and [repeated moves with fixed separators](power_conjugates.md). Compare markers, allowed indices and input cost before claiming optimality. |
| Can one prescribe both shortest length and number of wins? | [Minimum state counts and two spatial realizations](solution_size.md). Lean covers the deterministic optimization. The two motion arguments require separate review. |
| How efficiently can a tilt maze realize a table? | [Six tilts and volume bounds](tilt_depth.md), [permutation routing](tilt_router.md) and [transfer of mistakes and restarts](attempt_transfer.md) under settled commands. |
| Can reversible motions enforce directed choices? | [Three travel limits](universal_compile.md) and [prescribed rigid pieces](round_compiler.md) for acyclic programs with an orientation constraint. |
| Which spaces of solutions can arise? | [Stable finite diagrams](stable_diagrams.md), [spheres with two readings](two_meter_sphere.md), [finite presentations](group_axes.md) and [variable cyclic groups](loop_dial.md). The equivalence preserves the specified topology of solution families. |
| How many adjustable controls are essential? | [Coordinate and trial bounds](face_meters.md), [finite precision](detent_width.md), [network mergers](flat_orders.md), [position counts](flat_packing.md) and [savings with a common solution](axis_gap.md). |
| When does one route describe a whole family of motions? | [Convex passages](convex_words.md), [travel measurements](meter_probes.md), [flat gates](gate_roundtrip.md) and [the obstruction from curvature](curved_gate.md). |
| Can a small test set recover a mechanism? | [Sharp rectangular trials](box_readings.md), [reconstruction](rail_range.md), [shared rails](joint_rails.md) and [arbitrarily late disagreement](long_returns.md). |
| Can two machines be compared for all budgets? | [Finite signed tests](signed_gates.md) and [two planar polygons](planar_passages.md) delimit the [two-opening undecidability construction](two_integer.md). Dimension and budget conventions matter. |
| Which long-run features are computable? | [Rate approximation](route_rates.md), [infinitely many exposed rates](rate_corners.md) and [solution-count growth](price_entropy.md). Separate approximation from exact comparison. |
| Can a player trade cords for rotations? | [Hub and Rim](hand_thread.md) gives weighted winding bounds and optimal protocols under the specified manipulation rules. |

## Audit a claim

The [complete claim ledger](families.csv) includes supporting lemmas, replications and counterexamples. Filter `evidence` to `proof` or `lean`, inspect `result` and `limit`, then use `python -B lab/catalog.py tape_readout --related` with the chosen ID. See [tests and formal scope](experiments.md) and [physical interpretations](manifestations.md). Counts of ledger rows, Lean declarations and independent theorems answer different questions.

For a general physical realization theorem, the [remaining obligation](universal.md) is to prove both that intended plays lift to the mechanism and that every permitted physical play projects back with the promised observations, costs and reset behavior. None of these papers supplies that guarantee across every mechanism.

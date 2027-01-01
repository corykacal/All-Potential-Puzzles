# Experiments with changing solution spaces

These are research puzzles. Each paper gives the rules, the proof or computation, and the physical assumptions. For a quick hands-on trial, use the first three rows. Each can be played with household materials. The guided mechanisms below are theoretical designs. None of these experiments reports a successful print or a user trial.

## Try a puzzle

| What you need | Challenge | Where to check the answer |
|---|---|---|
| Six paper tiles | Rearrange 12A3BC into 13B2AC under the two window rules. One change makes the task impossible. | [Two windows](mission_search.md) · [Discovery algorithm](../lab/mission_search.py) <!-- claims mission_search mission_min --> |
| A die, squared paper and four counters | Visit each lower lane and restore the orientation. Swapping two forks changes 48 rolls to 80. | [Rolling missions](rolling_mission.md) · [Tests](../lab/test_rolling_mission.py) <!-- claims rolling_mission rolling_windows --> |
| Ten reversible cards and six piles of counters | Change the exposed triples while keeping the vacancies together. Try the short version before the 90-move rail. | [Three Empty Seats](incidence_assembly.md) · [Census](../lab/test_incidence_assembly.py) <!-- claims incidence incidence_search --> |
| Seven markers and a keeper | Secretly choose one of seven boards. First use independent probes. Then play without resets and price every refusal. | [Seven boards](face_twin_census.md) · [The Fifth Question](active_probe.md) <!-- claims face_twin face_twin_census active_probe --> |
| Six numbered tiles and a gate tile G | Delay G by one place while every intermediate order still solves the gate puzzle. | [One swap versus four](face_reroute.md) · [Checks](../lab/test_face_reroute.py) <!-- claims face_reroute face_reroute_dist --> |
| Six marked sectors and a crown | Work out how one changed contact can double the effort to move the crown, then study the wedge geometry. | [Crown Relay](solid_mission.md) · [Checks](../lab/test_solid_mission.py) <!-- claims solid_mission solid_gap --> |
| A word on paper or the ideal six-peg model | Cross out the withdrawn pegs and cancel inverse letters. How can three missions of 960 orders each have different strategy groups? | [Winding missions](rope_station.md) · [Checks](../lab/test_rope_station.py) <!-- claims rope_station rope_twins --> |

## Find a model or a counterexample

| Design goal | First result to read | Experiment |
|---|---|---|
| Count solutions while hiding a structural change | [Gate and rings](face_gate.md) · [Sharp timing theorem](face_trade.md) | [Generator](../lab/face_gate.py) · [Known trade bounds](face_trade_prior.md) <!-- claims face_gate face_gate_test face_trade face_trade_test face_trade_prior face_twofold --> |
| Understand the difference between positions and paths | [Equal-weight slice](face_path_space.md) · [Torus of shortest plays](face_length.md) | [Contact tests](../lab/test_face_length.py) <!-- claims face_path face_length face_length_test --> |
| Give each station pair a distinct type of solution | [Simultaneous realization](face_atlas.md) · [Limits](face_atlas_limits.md) | [Generator](../lab/face_atlas.py) · [Three-station twins](face_three.md) <!-- claims face_atlas face_atlas_test face_atlas_limits face_three face_three_test --> |
| Preserve every pairwise mission while changing the whole puzzle | [Winding numbers](atlas_cover.md) · [Surface bounds and prior work](atlas_prior.md) | [Generator](../lab/winding.py) · [Integer checks](../lab/test_winding.py) <!-- claims atlas_cover atlas_winding atlas_torsion atlas_prior atlas_bounds --> |
| Move all internal checks automatically | [Seven handles](face_mechanism.md) · [Fewer levers](lever_prior.md) | [Pose calculator](../lab/face_levers.py) · [What clearance changes](guided_robustness.md) <!-- claims face_mechanism face_mean_length lever_pairs lever_universal lever_slack lever_tie --> |
| Change the winning routes by repricing travel | [Route theorem and common landings](universal_realization.md) | [576 weighted comparisons](../lab/test_universal_realization.py) <!-- claims universal_routes universal_cuts universal_dock universal_prices --> |

## Evidence to reproduce

From the repository root use Python 3 and its standard library. The default lab suite includes smoke tests for the larger searches. The commands below reproduce additional experiments without keeping generated data.

~~~console
python -B lab/mission_search.py --mode challenge
python -B lab/mission_search.py --mode verify
python -B lab/face_atlas.py
python -B lab/winding.py 2
python -B lab/test_face_trade.py --full
python -B lab/test_face_twin_census.py --full
python -B lab/test_incidence_assembly.py --full
python -B lab/check_gate.py
~~~

The last command needs Lean 4.12. [Read the proof coverage](face_trade.md#lean-evidence-and-where-the-proof-stops) before citing it. The [general theorem](../proofs/GateLink.lean) connects the actual top faces with the exact timing counts. The [lower bound](../proofs/GateTiming.lean) and individual small cases complete the discrete evidence. The transfer to physical motion uses separate mathematical arguments. <!-- claims gate_threshold gate_link gate_timing gate_boundary gate_parity gate_small gate_four gate_cycles -->

For the rest of the catalog see the [puzzle inventory](manifestations.md). To find a proof by identifier use `python -B lab/catalog.py gate_link --related`.

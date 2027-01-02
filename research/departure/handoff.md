# Handoff · when two mechanisms force each other to reset

Put four horizontal sliders at the left and a vertical rail at zero. Finish with sliders 1 and 2 right, the others left, and the rail at 4. The four shafts turn freely wherever their lobes clear the sliders. The two gates share their inputs with the shafts.

**There is exactly one shortest sequence of 20 slider and rail steps.** This includes 16 flips and four rail steps. Rotor motion is free in this score. The [motion program](../../lab/handoff.py) supplies a feasible choice of 16 extra shaft turns. No minimum or uniqueness claim is made for those turns.

| Installed rules | Minimum counted steps | Extra above bare mechanism |
|---|---:|---:|
| Neither | 6 | 0 |
| Four cam shafts only | 10 | 4 |
| Two gate fields only | 8 | 2 |
| Both | 20 | 14 |

If the two effects simply added, the last cost would be 12. The eight further steps come from their interaction. This is a useful discovery objective because it holds the input coordinates, endpoints and score fixed across all four comparisons. Stacking unrelated tasks would not produce that increase.

## How to play on paper

Write the slider positions as bits 1 through 4, with weights 1, 2, 4, 8 respectively. Left is zero. A state is the sum of the weights on the right, plus a separate rail setting from 0 to 4. For example, $(7,1)$ means the first three sliders are right, the fourth is left and the rail is on 1. Start at $(0,0)$ and aim for $(3,4)$.

1. Flip one slider or step the rail one position in either direction.
2. Keep at least one entry true on each shaft. A positive number means that slider is right, a negative number means left.

| Shaft | First choice | Second choice | Third choice |
|---|---:|---:|---:|
| A | 1 | 2 | −3 |
| B | 1 | −2 | 3 |
| C | −1 | 2 | 4 |
| D | −2 | 3 | −4 |

3. At rail setting 1, slider 2 must be right and slider 4 left. At setting 3, both must be left. The rail imposes no other restrictions.

The first checkpoint requires 2 on and 4 off. Shaft D then needs no help, but the other shafts make access difficult. At the second checkpoint the gates require both off. The shortest path ends up resetting the entire bank between these checkpoints. The final two active sliders still have to be obtained again.

## Physical composition theorem

Use a bank of binary sliders with any number of [three-condition cam shafts](../puzzles/cam_bank.md) and any number of [independently translating gate rails](../universal/crossbar.md). Each cam reads three **distinct** sliders. A gate rule concerns a single binary slider and one rail position. Reported binary changes and one-position rail changes cost one each. Cam turns cost zero.

The following conditions suffice for equality of the registered puzzle graph's distance and the minimum reported cost over all continuous physical plays.

* The mechanisms share only their declared slider coordinates. The fixed and moving parts of different columns cannot collide elsewhere.
* Any physical pose admits the current reported values under every rule, including both old and new values at a reporting threshold. Ties in different coordinates must be permitted in every combination.
* A legal single-coordinate change has a common lift. A cam can be set to a condition true on both sides of the change. Every other column clears the full straight stroke. Changes to cam settings at fixed registered positions do not disturb the gates or each other.

**Proof for this mechanism family.** Use the [Cam Bank](../puzzles/cam_bank.md) two-threshold report. Change a left bit to right at 12.5 mm and return it to left at 11.5 mm. A selected false literal in that overlap still blocks its shaft, regardless of the rounding choices. Every shaft has at least one lobe within 60° of pointing down. Its literal must be true for all such choices.

For rail travel measured in steps, increment the reported setting at $j+5/8$ on the way up and decrement at $j+3/8$ on the way back across the same boundary. Thus a reported rail value differs by at most $5/8$ from the physical position. A reported bit differs by at most $12.5/24$ from its normalized physical position. Both are strictly less than the contact half-width $3/4$. A forbidden pair would therefore imply actual penetration. This also holds during any tied reports. Serialize simultaneous changes in any order. The resulting graph walk shows the lower bound even with simultaneous continuous controls. The gaps between the two directional thresholds prevent arbitrarily small shakes from repeatedly counting.

For the upper bound, consider a legal bit flip. Because the shaft uses three different sliders and is satisfied at each end, at least one condition on it stays true. Turn each shaft to such a condition by the short arc from its current true choice. The third lobe stays clear as shown in the component proof. No cam change is needed for a rail step. The [grid-edge argument](../universal/crossbar.md) allows the straight stroke in every crossing field. Perform the change and repeat. This lifts every finite legal route at the stated cost. ∎

This is a composition result with explicit physical hypotheses. It neither guarantees interchangeable devices under hidden observations nor says a static encoding preserves movement. A tuple selector can freeze a free bit as shown in [Crossbar](../universal/crossbar.md). The same local rule can also behave differently if a shutter conceals the choice needed for its lift.

## Contact dimensions

Keep the millimeter coordinates in [Cam Bank](../puzzles/cam_bank.md). Add a separate vertical rail centered at $x=256$ whose displacement $v$ ranges from 0 to 4 mm. For each of rows 2 and 4 put an upper rectangular probe centered at $(256,Y_i-2+v,-2.5)$, sized $(18,0.75,3)$, with the rail underside at $z=-1$. For a forbidden pair $(b,j)$ put a lower stud on that slider centered at $(256-24b+q_i,Y_i-2+j,-4)$, sized $(18,0.75,4)$.

| Slider | Forbidden pairs of bit and rail position |
|---|---|
| 2 | $(0,1),(1,3)$ |
| 4 | $(1,1),(1,3)$ |

The horizontal overlap test is $|q_i/24-b|<3/4$ and the vertical one is $|v-j|<3/4$. The two rows are 16 mm apart. The last cam shaft is at $x=192$. Its pads end by $x=233$, while the added probes start at $x=247$. The leftmost moving gate stud begins at $x=223$, clear of the shaft lobes. Guides keep the bodies in their planes. Shaft bearings, outer stops, rigidity, access, tolerances and handling still need a physical design and test. No hardware result is inferred from the score proof.

## Solution and deletion certificate

~~~text
rail 0      0 → 8 → 9 → 13 → 15 → 7
rail 1                              7
rail 2      0 ← 8 ← 9 ← 13 ← 15 ← 7
rail 3      0
rail 4      0 → 8 → 9 → 13 → 15 → 7 → 3
~~~

There are 31 legal registered states among 80 candidates and all 31 communicate. The shortest path is unique. Starting again from the full board, remove a single shaft or the gate field on a single slider.

| Omit | A | B | C | D | Gate 2 | Gate 4 |
|---|---:|---:|---:|---:|---:|---:|
| Steps | 10 | 8 | 8 | 16 | 10 | 12 |

Every rule affects the optimum, including the one with the smallest effect. [Independent tests](../../lab/test_handoff.py) reconstruct the permitted settings from pad, probe and cam coordinates, run a reverse search on every one of the 64 subsets of the six constraints, and replay the 36-action program. The analytic lift covers motion between those registrations. The proof here is handwritten.

~~~console
python -B lab/handoff.py audit
python -B lab/handoff.py layout
python -B lab/handoff.py moves
python -B -m unittest lab.test_handoff
~~~

## What to look for next

A repeatable test for a candidate pair of mechanisms is to hold their shared controls and endpoints fixed, solve all four installations, and compute $D_{AB}-D_A-D_B+D_0$. Require a positive excess, individual deletion witnesses, no spurious continuous route, and a feasible lift of the winning path before describing the extra moves as a physical interaction. A large value alone cannot establish human difficulty, surprise or historical originality.

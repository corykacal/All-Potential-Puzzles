# What already exists, and what to test next

The narrowest comparison is usually the most useful. **Compare the pieces, legal motions, observation rule, stopping condition and cost separately.** A historical match to one of these can be informative even when the whole puzzle differs. This targeted literature and catalogue review cannot establish worldwide originality.

## Synchronized tracks, discs and visible checkpoints

| Precedent | What it establishes | Question for this project |
|---|---|---|
| [Samuel L. Saunders, US766118A, 1904, claim 3](https://patents.google.com/patent/US766118A/en) | Centrally pivoted discs carry slots at common radii. A headed pin can travel through the stack to the rim. This is a direct mechanical precedent. | Can three individually unbranched paths force the pin to make many reversals, with a verifiable optimum? |
| [James V. Whittaker, A Mountain-Climbing Problem, 1966](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/24DDEE1D1D12B913D8654773A0DED805/S0008414X00040839a.pdf/a-mountain-climbing-problem.pdf) and [CMU, Level with Me](https://www.cs.cmu.edu/puzzle/solution12.pdf) | The two-climber problem studies synchronized elevation. The CMU solution builds a finite graph from equal-height pairs. | Prove the conditions for more tracks separately. Preserve the location on each path when the same height recurs. |
| [G. Schwandtner on J.-C. Constantin's Kugellager, §§2–7](https://www.schwandtner.info/publications/Kugellager.pdf) and [Goh Pit Khiam, Design of N-ary Mechanical Puzzles, pp. 26–31](https://puzzles.schwandtner.info/compendium/extras/Design%20of%20N-ary%20Mechanical%20Puzzles%2015122014.pdf) | A common slider can constrain several followers. Long recursive solutions, mixed radices, pins and plates have precedents. | Compare unit height changes, monotone runs, and hand actions separately. A long forced sequence can offer very few decisions. |
| [J. Varga, EP0097141A2, 1983](https://patents.google.com/patent/EP0097141A2/en) and [Jonathan Weinel, EVA London 2021, figures 3–4](https://gala.gre.ac.uk/id/eprint/34056/1/34056_WEINEL_Worship_the_penguin.pdf#page=3) | Superimposed moving parts can reveal a figure. Weinel used three perforated discs on a shaft with one successful light registration among 64 settings. | Can a player reach a prescribed pattern while the follower is still engaged? How far is the shortest such route from a plain escape? |

If the five-light pattern may rotate freely relative to the pin, a second, isolated registration appears in the full product of the three paths. Requiring the crescent to face the pin excludes it. See the [registration argument](embodiments.md#the-five-light-test) for the distinction.

## Relay, Switchback and winding

- [On Understanding Disentanglement Puzzles, Bridges 2023](https://archive.bridgesmathart.org/2023/bridges2023-353.pdf) compares wire assemblies in physical and configuration space. [Thoresen's design proposal](https://mht.wtf/proposal-wire-puzzles.pdf) separates puzzle design from wire geometry. For the [original frames](../../THEORY.md), check the gate lower bound independently from the continuous clearance witness. A jammed realization can preserve the entire list of nominal gates.
- [Demaine and colleagues, Picture-Hanging Puzzles](https://erikdemaine.org/papers/PictureHanging_TOCS/) construct tangles with specified behavior when nails are removed. [Erickson's homotopy notes](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/03-homotopy-testing.html) explain reduced crossing sequences in a punctured plane. A rule that cancels neighboring inverse letters can distinguish paths with the same signed totals. To claim a real cord obeys this rule, specify the endpoints, obstacles, crossing conventions and permitted deformations.
- [Barrett, Jacob and Marathe, Formal Language Constrained Path Problems](https://digital.library.unt.edu/ark%3A/67531/metadc693181/) treat shortest walks with accepted label sequences. A winding objective can require revisiting a position. Discarding all revisits can destroy the solution. Compare plain escape, winding alone, sighting alone and both obligations on the same mechanism.

## False Twin and the difference between a fit and an assembly

The closest catalogue match is Guy Brette's *4 Identical Piece ll* (2008). [Ishino's rectangular catalogue, 32 units](https://puzzlewillbeplayed.com/CubePuzzles/Rect.html) lists four copies of piece 8/1972, no voids and a 4 × 4 × 2 target. [Ishino's layer diagrams, entry 1972 paired with 2826](https://puzzlewillbeplayed.com/CubePuzzles/5x5x5-C8.html) show an occupied bounding box of 4 × 2 × 2. The table's 5 × 5 × 5 refers to a separate packing experiment.

The candidate cell set, with each triple read as xyz, is `000 010 020 120 001 121 131 231`. Its spans including voxel widths are 3 × 4 × 2. Sorting these spans distinguishes the two pieces even under reflection. This rules out that specific match. Equal bounding boxes elsewhere would require an actual congruence test.

[Bill Cutler's program history](https://billcutlerpuzzles.com/stock/program_history.html) documents assembly generation and disassembly testing in 1974. [BurrTools](https://burrtools.sourceforge.net/gui-doc/ConceptsandDefinitions.html) explicitly distinguishes an assembly from a solution. [Chen and colleagues, SIGGRAPH 2022](https://sutd-cgl.github.io/supp/Publication/papers/2022-SIGGRAPH-High-LevelPuzzle.pdf) search disassembly graphs including moving subassemblies. [Goertzen's mathematical treatment](https://arxiv.org/abs/2405.17644) gives a route to proving interlocking through infinitesimal motions under specified assumptions.

[Sicherman's Entangled Polycubes](https://sicherman.net/ctangle/index.html) records a five-piece inseparable 2 × 4 × 4 box and examples that can separate only after less obvious motions. False Twin asks whether the *same four congruent pieces* have both a locked and a playable packing.

For [False Twin](../puzzles/false_twin.md), count proper box rotations consistently, test moving pairs and state exactly which rotations the obstruction covers. Recheck a lock after adding [manufacturing clearance](../puzzles/cage_tolerance.md).

## Ferry and the moving vacancy

Constantin's [Metamorphose](https://mypuzzlecollection.blogspot.com/2014/01/metamorphose.html) combines sliding and packing across compartments. The [sliding puzzle catalogue](https://www.robspuzzlepage.com/sliding.htm) records *Tit-Bits Teaser No. 6* (1932) and *Qubigon*, both involving a removable marker. [Bickford's enumeration](https://nbickford.wordpress.com/2013/11/13/sliding-block-puzzles-part-4-of-3/) treats polyomino placements with voids.

[Ferry's specific test](../puzzles/ferry.md) is relocation of an entire P-shaped vacancy in one 5 × 5 tray. Keep the other six orientations fixed, remove only P and test whether P can be replaced at its prescribed berth. Record unit slides separately from straight glides. Free rotation, lifting a second piece or accepting any P-shaped gap changes the search.

## Breakwater and loss of one post

[OEIS A270668](https://oeis.org/A270668) and [Mathar's derivation](https://oeis.org/A270668/a270668.pdf) give 196 domino tilings of the 5 × 5 board with the center free, counting rotations and reflections separately. This checks the [input population](../puzzles/barrier_census.md) before geometry enters.

[Clearance-based caging](https://link.springer.com/article/10.1007/s10514-021-09969-6) evaluates escape paths. [Korman and colleagues on barrier resilience](https://arxiv.org/abs/1302.4707) study the fewest obstacle deletions that connect two points. Here a puck becomes a point after increasing each post radius by the puck radius. Place the second point beyond all enlarged posts in an unbounded exterior. Require an escape for the small puck and confinement for the large one after **each** single deletion. Two drawn loops that share a critical post may fail this test.

## Selectors, moving bays and twisty joints

[Wiggs and Taylor, US4869506A](https://patents.google.com/patent/US4869506A/en) use axially movable selector gears to change which dials turn together. [Sun and Zheng](https://www.cs.columbia.edu/cg/twisty/) construct nonblocking twisty joints by exploiting spatial symmetries. In [Crossfeed](rotations.md), the important constraint is precisely when the selector can change the direction of coupling. A free intermediate position or lost tooth registration could defeat the obstruction.

[Alpert, Kahle and MacPherson](https://arxiv.org/abs/1908.04241) study hard discs in strips of different widths. Passing Bay uses a local widening to enable an exchange. Check that the whole swap fits the finite chamber and that its closed surroundings cannot permit a second exchange.

## Hidden information and common controls

[Goldberg's sensorless parts orienting](https://goldberg.berkeley.edu/Orienting-Polygonal-Parts-without-Sensors-Algorithmica-1993.pdf) shows how a common action sequence can collapse uncertainty. [O'Kane and LaValle](https://lavalle.pl/papers/OkaLav05.pdf) study localization with limited sensing. For [Night Crossing](hidden_state.md), compare strategies under identical control rules. A click at a stop, visible overshoot, extra resistance or a peek during reset may give the player a different observation channel.

[Blumenberg, Schmidt and Becker](https://arxiv.org/abs/2307.02873) plan under global tilts in a grid world. Split Incline instead depends on the separation of physical breakaway thresholds. Test both blocks over the full tolerance range, including whether shaking or a second command would change the game.

## Before reporting a discovery

Record the smallest reproducible instance, closest known analogue, one rule whose removal changes the result, and a replay or obstruction for each comparison. Keep priority claims, human testing and manufacturing evidence separate from [the model contract](model_contract.md).

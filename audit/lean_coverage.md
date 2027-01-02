# Which puzzle proofs has a computer checked?

**Lean 4.12 rechecks the theorems in every Lean file of this repository. At the time of this comparison these were 4,172 theorems in 122 files and 410 in fifteen new ones. All of them rest on the three standard axioms and nothing else. We compared every one of these files with the sentences that cite it and found no claim that says more than its theorem. The fifteen new files prove steps that were on paper before, among them the slope theorem for every finite blind tilt board and the largest peg puzzle with ten passes.**

Lean stood behind 122 of the then 949 rows of the [claim ledger](../research/families.csv). Another 727 rows have a written proof that no program has checked. This note says what the checked part covers and where it stops. The [table of all files](lean_audit.md) gives one verdict for each.

## Try it

**By computer.** In the [eleven chambers](../research/tilt/corner_slope.md#eleven-chambers-that-need-a-retreat) a script that survives $k$ lost calls needs exactly $3k+4$ calls. Run the check of that file.

~~~sh
python -B lab/check_station.py --only RetreatBoard --quiet
~~~

Then open [RetreatBoard.lean](../proofs/RetreatBoard.lean), change `3*k+4` to `3*k+3` in the theorem `price` and run it again. Lean refuses, and it names the two steps that now fail.

**By hand.** Write any string of five zeros and five ones. Here are fifteen ways to pair ten positions without crossings. Read 0 as an opening bracket and 1 as the closing one.

~~~text
0000011111  0000111101  0001110011  0011000111  0100001111
0000110111  0001001111  0001101101  0001100111  0010011101
0011010011  0011001101  0100110011  0100100111  0100011011
~~~

At least one of them pairs each zero of your string with a one. This small fact is the heart of the ten-pass peg theorem below.

## What a check means

Three questions have to be answered for every file.

1. **Does Lean accept it?** One command compiles all files from source.
2. **What does it assume?** Lean lists the axioms under each theorem. We allow `propext`, `Quot.sound` and `Classical.choice`, which are part of ordinary mathematics. An unfinished proof would show `sorryAx`. None does.
3. **Does it say what the note says?** No program answers this, so we read each statement with its definitions and hypotheses. We looked for hypotheses that nothing satisfies, definitions that make a claim empty, assumptions that already contain the conclusion, and models that differ from the one in the note.

Many files start from a list of laws instead of a puzzle. There the third question becomes whether something satisfies the laws. Most of these files contain an example. For four others an [exact test](../lab/test_lean_coverage.py) supplies one in fractions.

## Boards instead of laws

[CornerSlope.lean](../proofs/CornerSlope.lean) proves the slope theorem for abstract commands that obey certain laws. That real boards obey them was a written argument. [LatticeBoard.lean](../proofs/LatticeBoard.lean) now starts from a finite list of cells in $\mathbb Z^d$ and one rule. The bead moves one cell at a time and stops when the next cell is missing. Let $L_k$ be the fewest calls that bring every start to the goal although $k$ calls may be lost.

**Theorem (Lean).** Suppose every axis varies on the board. If the goal is a corner, and no other cell is blocked for all $d$ calls towards it, then $L_k$ exists for every $k$ and $L_k=dk+C$ for all large $k$, with $d\le C\le dR$. Here $R$ is the largest distance to the goal, summed over the axes. On every other board $L_k\ge(d+1)(k+1)$ whenever a script exists. So the eventual price $dk+C$ occurs for the first kind of board only.

**Why boards obey the laws.** Let $c$ be the call towards the goal on axis $i$. Call a cell *low* for $c$ if its coordinate $i$ differs from that of the goal.

* No other call repairs a low cell. A call on another axis keeps coordinate $i$, and the opposite call moves it further away.
* If a cell is not low for $c$, the next cell in direction $c$ would lie beyond the extreme coordinate of the goal. It is missing, so $c$ does nothing.
* A cell that is low for no call is the goal.
* A call towards the goal that moves the bead lowers its summed distance.

These are the laws of the abstract theorem. If the goal is not a corner, some axis needs both directions. Every needed call must occur $k+1$ times, since otherwise the keeper removes all its copies. That gives $(d+1)(k+1)$. ∎

[PlanarBoard.lean](../proofs/PlanarBoard.lean) treats two axes in the same way and proves the bounds of [the corner theorem](../research/tilt/tilt_corner.md#the-corner-theorem) for every such board. [BypassBoard.lean](../proofs/BypassBoard.lean) builds the board of that note for every $H\ge3$ and proves
$$L_k=\min\{3(k+1),\,H+2k\}\qquad\text{for all }k\ge0 .$$
[RetreatBoard.lean](../proofs/RetreatBoard.lean) proves both prices of the eleven chambers, and that every shortest script steps away from the goal exactly once. [BoardProduct.lean](../proofs/BoardProduct.lean) proves that the prices of separate boards add.

## Ten passes hold 32,768 pegs

The [peg note](../research/words/peg_codes.md) turns a tree of pegs into sets of noncrossing pairings. Sets on one branch must be disjoint, and a depth of $k$ allows $2^k$ pegs. [PegCodes.lean](../proofs/PegCodes.lean) proves this reduction. The depth 15 for ten passes came from an exhaustive Python search. [PegTable.lean](../proofs/PegTable.lean) now proves the whole table with a short certificate.

**Proof for ten passes.** Each set consists of the pairings that join opposite signs and also opposite digits of some balanced string. For alternating signs every noncrossing pairing joins opposite signs. By the list above each set then contains one of the fifteen pairings, and disjoint sets contain different ones. So there are at most fifteen. For any other signs at most fourteen pairings are available at all. Fifteen strings in the file have disjoint sets, which attains the bound. ∎

Lean checks the list against all 252 balanced strings. It also proves that only alternating signs reach each maximum, and that an odd number of passes never works.

## The map

| Topic | Lean files | Checked | Still on paper |
|---|---|---|---|
| [Blind boxes that lose calls](../research/tilt/corner_slope.md) | [CornerSlope](../proofs/CornerSlope.lean) [LatticeBoard](../proofs/LatticeBoard.lean) [CornerBlock](../proofs/CornerBlock.lean) [PlanarBoard](../proofs/PlanarBoard.lean) [BypassBoard](../proofs/BypassBoard.lean) [RetreatBoard](../proofs/RetreatBoard.lean) [BoardProduct](../proofs/BoardProduct.lean) [SwitchTimes](../proofs/SwitchTimes.lean) [ChainGrid](../proofs/ChainGrid.lean) [BeaconRate](../proofs/BeaconRate.lean) [BlindTilt](../proofs/BlindTilt.lean) [StairUpper](../proofs/StairUpper.lean) [StairLower](../proofs/StairLower.lean) | The slope theorem for all finite boards, the price in the plane, Bypass for every $H$, the eleven chambers, separate boards, [Blind Beacon](../research/tilt/beacon_rate.md) and [staircases](../research/tilt/tilt_chain.md) | Where the formula $dk+C$ begins, the number of shortest scripts, the tower that continues a plane board on further axes |
| [Pegs and one cord](../research/words/peg_codes.md) | [PegCodes](../proofs/PegCodes.lean) [PegTable](../proofs/PegTable.lean) | Which trees of pegs work for a list of passes, and the table through ten passes | Growth for many passes, arbitrary orders of the pegs |
| [Priced boards, stations and observers](../research/universal/prices.md) | [Prices](../proofs/Prices.lean) [PriceTheorem](../proofs/PriceTheorem.lean) [Greedy](../proofs/Greedy.lean) [StationBound](../proofs/StationBound.lean) [StationTheorem](../proofs/StationTheorem.lean) [SpineSearch](../proofs/SpineSearch.lean) [Layers](../proofs/Layers.lean) [Lifting](../proofs/Lifting.lean) [Budgets](../proofs/Budgets.lean) [Probes](../proofs/Probes.lean) [Interfaces](../proofs/Interfaces.lean) [Counts](../proofs/Counts.lean) [Sensors](../proofs/Sensors.lean) [LongAmbush](../proofs/LongAmbush.lean) [History](../proofs/History.lean) [StationMemory](../proofs/StationMemory.lean) [Docking](../proofs/Docking.lean) [DockRank](../proofs/DockRank.lean) [Puzzle](../Puzzle.lean) | When one price for both directions can enforce a directed puzzle, [the fewest stations](../research/boards/spine.md) of a board, 135 moves for [Combined Crescent](../research/observation/history_proof.md), how late the first [ambiguous record](../research/observation/sensors_lean.md) can come | The 2,304 best plays of Combined Crescent, channels for a moving ball |
| [Combs, dials and exact readings](../research/puzzles/comb_fit.md) | [CombFit](../proofs/CombFit.lean) [Tolerance](../proofs/Tolerance.lean) [MeterProduct](../proofs/MeterProduct.lean) [DetentTheorem](../proofs/DetentTheorem.lean) [FlatLattice](../proofs/FlatLattice.lean) [FlatOrders](../proofs/FlatOrders.lean) [SlidingMaximum](../proofs/SlidingMaximum.lean) [SharedPrecision](../proofs/SharedPrecision.lean) [SignedRounding](../proofs/SignedRounding.lean) [FourSettings](../proofs/FourSettings.lean) [ProbeTips](../proofs/ProbeTips.lean) [ClockGap](../proofs/ClockGap.lean) [IntegerPenalty](../proofs/IntegerPenalty.lean) | When teeth, dial marks and travel readings enforce a table exactly, and the smallest readings for a fixed plan | Searches over all plans, drawings of graphs, housings |
| [Switches watched at a gate](../research/spaces/face_trade.md) | [GateTransport](../proofs/GateTransport.lean) [GateThreshold](../proofs/GateThreshold.lean) [GateBoundary](../proofs/GateBoundary.lean) [GateLink](../proofs/GateLink.lean) [GateFour](../proofs/GateFour.lean) [GateSmall](../proofs/GateSmall.lean) [GateCycles](../proofs/GateCycles.lean) [GateParity](../proofs/GateParity.lean) [GateTiming](../proofs/GateTiming.lean) [Exchange](../proofs/Exchange.lean) [FaceLift](../proofs/FaceLift.lean) | Equal timing records for boards with different loops, the fewest switches that can hide one, 36, 648 or 684 shortest solutions of [Exchange](../research/puzzles/exchange.md) | Solution spaces as shapes, hidden sliders |
| [Words of crossings and their bills](../research/travel/return_words.md) | [ReturnWords](../proofs/ReturnWords.lean) [BoxReadings](../proofs/BoxReadings.lean) [RailPairs](../proofs/RailPairs.lean) [ResidualTest](../proofs/ResidualTest.lean) [FoldBound](../proofs/FoldBound.lean) [ResetPrice](../proofs/ResetPrice.lean) [OrbitTrace](../proofs/OrbitTrace.lean) [OrbitPath](../proofs/OrbitPath.lean) [OrbitForce](../proofs/OrbitForce.lean) [OrbitTransfer](../proofs/OrbitTransfer.lean) [Survival](../proofs/Survival.lean) [FiveSurvival](../proofs/FiveSurvival.lean) [SliderRecovery](../proofs/SliderRecovery.lean) | Short trials that decide all longer ones, exact bills of alternating words, error estimates for encoded machines | The compiler from machines to passages, undecidability, attained length bounds |
| [Solution spaces that grow with a budget](../research/spaces/filtration.md) | [FilteredDiagram](../proofs/FilteredDiagram.lean) [ForkGap](../proofs/ForkGap.lean) [ForkBound](../proofs/ForkBound.lean) [ResourceDimension](../proofs/ResourceDimension.lean) [PeakRecovery](../proofs/PeakRecovery.lean) [PeakBudget](../proofs/PeakBudget.lean) [AxisGraph](../proofs/AxisGraph.lean) [RoofGates](../proofs/RoofGates.lean) [StableRows](../proofs/StableRows.lean) [ProjectionTrim](../proofs/ProjectionTrim.lean) [SpineTravel](../proofs/SpineTravel.lean) | Finite tests for stages and projections, lower bounds on the number of travel limits, records of peaks | The homotopy type of each continuous solution space |
| [Links, clocks and continuous setups](../research/departure/section_links.md) | [SectionLinks](../proofs/SectionLinks.lean) [ShellLift](../proofs/ShellLift.lean) [Departure](../proofs/Departure.lean) [FourSpurs](../proofs/FourSpurs.lean) [ColorProjection](../proofs/ColorProjection.lean) [ScalarBox](../proofs/ScalarBox.lean) [LaneDecoder](../proofs/LaneDecoder.lean) [SurfaceCore](../proofs/SurfaceCore.lean) | Link tests, suspension, waiting at an endpoint, [stroke words](../research/universal/lane_plate.md) and the finite tables behind four movers | Manifold recognition, dimension counts, exact contact geometry |
| [Reversible buttons and hidden slots](../research/boards/branch_slots.md) | [SignedReturn](../proofs/SignedReturn.lean) [BranchSlots](../proofs/BranchSlots.lean) [DelayProfile](../proofs/DelayProfile.lean) [DelaySlots](../proofs/DelaySlots.lean) [PeakPath](../proofs/PeakPath.lean) [PeakCharge](../proofs/PeakCharge.lean) [BlockSize](../proofs/BlockSize.lean) [BlockBuild](../proofs/BlockBuild.lean) [BlockMinimum](../proofs/BlockMinimum.lean) [TiltRuns](../proofs/TiltRuns.lean) | Fewest hidden slots and branches in each stated model, the [smallest machine](../research/universal/solution_size.md) with a given number of shortest wins, traffic on one lane | The general compiler for signed histories, duality for the worst case, printed plates |
| [Loops, scans and counters](../research/words/run_marker.md) | [ThreePass](../proofs/ThreePass.lean) [PassSteps](../proofs/PassSteps.lean) [FourSlots](../proofs/FourSlots.lean) [OppositeScans](../proofs/OppositeScans.lean) [TwoScans](../proofs/TwoScans.lean) [RunMarker](../proofs/RunMarker.lean) [GraphReadout](../proofs/GraphReadout.lean) [ShiftReadout](../proofs/ShiftReadout.lean) [ProbeInversion](../proofs/ProbeInversion.lean) [CentralPairs](../proofs/CentralPairs.lean) [TriangleWords](../proofs/TriangleWords.lean) [PowerWeights](../proofs/PowerWeights.lean) [PowerClosure](../proofs/PowerClosure.lean) [OrbitConjugacy](../proofs/OrbitConjugacy.lean) [TapeAction](../proofs/TapeAction.lean) [TapeSupport](../proofs/TapeSupport.lean) [TapePeriod](../proofs/TapePeriod.lean) [TapeReadout](../proofs/TapeReadout.lean) [TapeRange](../proofs/TapeRange.lean) [TapeEnumeration](../proofs/TapeEnumeration.lean) [SinglePeriod](../proofs/SinglePeriod.lean) [FullPeriod](../proofs/FullPeriod.lean) [UniversalPanel](../proofs/UniversalPanel.lean) [PanelRanks](../proofs/PanelRanks.lean) [CosetRefinement](../proofs/CosetRefinement.lean) [ShortWords](../proofs/ShortWords.lean) | What one to four scans decide, [two moves and one formula](../research/words/power_period.md) for every table, which groups fill a [whole table of outputs](../research/words/power_range.md) | Embeddings into finitely presented groups, the last step that excludes a full period, loops in real housings |
| [Small triangulated rooms](../research/spaces/third_row.md) | [PlaneMinimum](../proofs/PlaneMinimum.lean) [PlaneRows](../proofs/PlaneRows.lean) [FifthPatch](../proofs/FifthPatch.lean) [FifthFlow](../proofs/FifthFlow.lean) [TorsionVertex](../proofs/TorsionVertex.lean) [TorsionCircuit](../proofs/TorsionCircuit.lean) [TorsionCounts](../proofs/TorsionCounts.lean) [TowerProduct](../proofs/TowerProduct.lean) [TowerNorm](../proofs/TowerNorm.lean) | Six rows for [any number of planes](../research/spaces/plane_min.md), counts for orders three, four and five, the bound for [towers of cubes](../research/words/word_resources.md) from local data | The reduction from a room to its core, geometric estimates |
| [Braids and clasps](../research/words/band_locked.md) | [BandBarrier](../proofs/BandBarrier.lean) [BlockOrder](../proofs/BlockOrder.lean) | Lower bounds for clasps and [braid windows](../research/words/braid_window.md) once words are lists | The passage from words to lists, matching upper bounds |

## What no file covers

Four kinds of step stay outside Lean everywhere.

* **From motion to records.** Lean starts when a play has become a word, a list of stations or a table. That a rigid mechanism produces exactly these records is a written argument about its geometry.
* **Shapes of solution spaces.** Homotopy equivalences, manifold recognition and dimension counts are written proofs. Lean checks the finite combinatorics they use.
* **Published theorems.** Embeddings into finitely presented groups, asphericity and the undecidable source problems enter as hypotheses or stay in the notes.
* **Parts.** Tolerances of a print, friction and the behavior of a player need trials. No file claims them.

## What the comparison corrected

The old station check listed 98 files. It left out 23 others and `Puzzle.lean`, and for [TowerProduct.lean](../proofs/TowerProduct.lean) it asked about six definitions instead of the fourteen theorems. The [checker](../lab/check_station.py) now finds every file and every theorem by itself. Two notes understated what Lean does. [Spine control](../research/departure/spine_control.md) said that it had no Lean verification, although [SpineTravel.lean](../proofs/SpineTravel.lean) proves one of its steps.

## Reproduce

~~~sh
python -B lab/check_station.py --jobs 4 --quiet
python -B lab/test_check_station.py
python -B lab/test_lean_coverage.py
~~~

The first command needs Lean 4.12 and at least fifteen minutes of processor time. The tests need no Lean. They repeat the peg table by cancelling real cord words for every schedule through ten passes, play the eleven chambers and the Bypass boards by brute force, compare the slope theorem with a search on small boards, and test the abstract laws in exact fractions.

## Scope and limits

A green check says that the conclusion follows from the definitions in the file. It does not say that the definitions are the right ones. We judged that by reading, and a second reader may see something we missed. The comparison covers the 122 Lean rows. It is no review of the 727 written proofs.

The board theorem counts calls in a model with complete slides and a start in any cell. It says nothing about a real bead, for which see [the drive assumptions](../research/tilt/tilt_turn.md). Where the formula $dk+C$ begins, and how many shortest scripts there are, remains on paper or [open](../research/open_questions.md).

Files added later, such as those on [bars](../research/bars/pair_gates_lean.md), [mazes](../research/bars/three_mazes_lean.md) and [Night Line](../research/travel/night_formal.md), pass the same check but were not part of this comparison. No claim of priority is made, and nothing here has been printed or played.

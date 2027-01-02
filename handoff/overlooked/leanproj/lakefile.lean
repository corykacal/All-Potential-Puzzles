-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Lake
open Lake DSL System
open Lean (Name NameMap)

/-!
`lake build` compiles Puzzle.lean and every file in proofs/ with Lean 4.12. There are no
packages to download. A new file in proofs/ is found without an entry here.

Most files name what they need with `import`. The files in `joined` have no import lines and
say in their first comment which files come before them. For these the build compiles a copy
in .lake/joined with the import lines put in front of line 1, so line numbers stay the same.
The files in proofs/ are never changed. The list is the table DEPS of lab/check_station.py,
and lab/test_axioms.py compares the two.
-/

package puzzles

def joined : Array (Name × Array Name) := #[
  (`BeaconRate, #[`BlindTilt]),
  (`BlindPlay, #[`UniversalPuzzle]),
  (`BlockMinimum, #[`BlockSize, `BlockBuild]),
  (`BoardProduct, #[`CornerSlope]),
  (`BypassBoard, #[`CornerSlope, `CornerBlock, `LatticeBoard, `PlanarBoard]),
  (`CentralPairs, #[`GraphReadout, `ShiftReadout]),
  (`CircuitBox, #[`UniversalPuzzle]),
  (`CosetRefinement, #[`UniversalPanel]),
  (`DelaySlots, #[`DelayProfile]),
  (`DetentTheorem, #[`MeterProduct]),
  (`FifthFlow, #[`TorsionVertex]),
  (`FiveSurvival, #[`Survival]),
  (`FlatLattice, #[`FlatOrders]),
  (`FreeLabels, #[`UniversalPuzzle, `SwitchCount]),
  (`FullPeriod, #[`ThreePass, `SinglePeriod]),
  (`LatticeBoard, #[`CornerSlope]),
  (`LongAmbush, #[`Sensors]),
  (`NightGap, #[`NightLine]),
  (`NightReach, #[`NightLine, `NightGap]),
  (`NoIdleLoops, #[`UniversalPuzzle]),
  (`OneLatch, #[`PlatesOnRods]),
  (`OneMaze, #[`StepGraphs]),
  (`OppositeScans, #[`ThreePass]),
  (`OrbitConjugacy, #[`ThreePass]),
  (`OrbitPath, #[`OrbitForce]),
  (`PanelRanks, #[`UniversalPanel]),
  (`PassSteps, #[`ThreePass]),
  (`PegTable, #[`PegCodes]),
  (`PlanarBoard, #[`CornerSlope, `CornerBlock, `LatticeBoard]),
  (`PlaneRows, #[`PlaneMinimum]),
  (`PowerClosure, #[`ThreePass]),
  (`PowerWeights, #[`ThreePass, `TriangleWords]),
  (`PriceTheorem, #[`Prices, `StationBound]),
  (`ProbeInversion, #[`ThreePass]),
  (`PuzzleLimits, #[`UniversalPuzzle]),
  (`RetreatBoard, #[`CornerSlope]),
  (`ShellLift, #[`SectionLinks]),
  (`ShiftReadout, #[`GraphReadout]),
  (`SinglePeriod, #[`ThreePass]),
  (`SlimBox, #[`UniversalPuzzle, `CircuitBox]),
  (`SpineSearch, #[`Prices, `StationBound, `PriceTheorem, `StationTheorem]),
  (`SpineTravel, #[`SectionLinks]),
  (`StableRows, #[`ProjectionTrim]),
  (`StairLower, #[`StairUpper]),
  (`StationTheorem, #[`Prices, `StationBound, `PriceTheorem]),
  (`SwitchCount, #[`UniversalPuzzle]),
    (`SwitchTimes, #[`CornerSlope, `CornerBlock, `LatticeBoard, `PlanarBoard, `BypassBoard,
    `BoardProduct]),
  (`TapeAction, #[`ThreePass]),
    (`TapeEnumeration, #[`ThreePass, `TapeAction, `TapeSupport, `TapePeriod, `TapeReadout,
    `TapeRange]),
  (`TapePeriod, #[`TapeSupport]),
  (`TapeRange, #[`ThreePass, `TapeAction, `TapeSupport, `TapePeriod, `TapeReadout]),
  (`TapeReadout, #[`ThreePass, `TapeAction, `TapeSupport, `TapePeriod]),
  (`ThreeMazes, #[`StepGraphs]),
  (`TriangleWords, #[`ThreePass]),
  (`TwoPositions, #[`StepGraphs, `OneMaze]),
  (`TwoQuaternions, #[`ThreePass]),
  (`TwoScans, #[`ThreePass, `OppositeScans, `ProbeInversion]),
  (`UnwindBars, #[`PairGates, `StepGraphs, `Unwind])
]

/-- Build one file after the files it needs. `done` holds the jobs that exist already. -/
partial def compile (root : FilePath) (module : Name) :
    StateT (NameMap (BuildJob Unit)) FetchM (BuildJob Unit) := do
  if let some job := (← get).find? module then
    return job
  let folder := if module == `Puzzle then root else root / "proofs"
  let source := folder / s!"{module}.lean"
  let before := joined.find? (·.1 == module) |>.map (·.2)
  let needs ← match before with
    | some names => pure names
    | none =>
      let header ← Lean.parseImports' (← IO.FS.readFile source) source.toString
      header.map (·.module) |>.filterM fun name => (root / "proofs" / s!"{name}.lean").pathExists
  let mut deps := #[]
  for name in needs do
    deps := deps.push (← compile root name)
  let all := BuildJob.mixArray deps
  let job ← withRegisterJob module.toString do
    all.bindSync fun _ (depTrace : BuildTrace) => do
      let olean := root / ".lake" / "build" / "lib" / s!"{module}.olean"
      let srcTrace : BuildTrace ← computeTrace (TextFilePath.mk source)
      let needTrace : BuildTrace := pureHash (needs.map (·.toString))
      let trace := (← getLeanTrace).mix <| srcTrace.mix <| needTrace.mix depTrace
      let built ← buildFileUnlessUpToDate olean trace do
        let mut (file, folder) := (source, folder)
        if before.isSome then
          folder := root / ".lake" / "joined"
          file := folder / s!"{module}.lean"
          createParentDirs file
          let front := String.join (needs.toList.map fun name => s!"import {name} ")
          IO.FS.writeFile file (front ++ (← IO.FS.readFile source))
        compileLeanModule file olean (olean.withExtension "ilean") none none
          (← getLeanPath) folder #[] {} #["-j1"] (← getLean)
      return ((), built.mix depTrace)
  modify (·.insert module job)
  return job

/-- Every Lean file of the library. -/
@[default_target]
target proofs (pkg) : Unit := do
  let root ← IO.FS.realPath pkg.dir
  let mut names := #[`Puzzle]
  for entry in ← (root / "proofs").readDir do
    if entry.path.extension == some "lean" then
      names := names.push (.mkSimple (entry.path.fileStem.getD ""))
  let build : StateT (NameMap (BuildJob Unit)) FetchM (Array (BuildJob Unit)) :=
    (names.qsort (·.toString < ·.toString)).mapM (compile root)
  let (jobs, _) ← build.run {}
  return BuildJob.mixArray jobs

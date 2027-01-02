#!/bin/bash
# one Lean run after another, types only
export PATH=/root/lean/lean-4.12.0-linux/bin:$PATH
P=/root/app/proofs
D=/root/out/audit/loops
go() { # name files... ; names come from stdin
  local n=$1; shift
  { for f in "$@"; do cat $P/$f.lean; echo; done; cat; } > $D/$n.in
  local a=$(date +%s)
  lean --stdin < $D/$n.in > $D/$n.log 2>&1
  echo "$n exit $? seconds $(( $(date +%s) - a ))" >> $D/summary.txt
  rm $D/$n.in
}
: > $D/summary.txt
go noidle UniversalPuzzle NoIdleLoops <<'L'

open NoIdleLoops in
#check @quiet_walks
#check @NoIdleLoops.same_trace
#check @NoIdleLoops.both_orders
#check @NoIdleLoops.right_idles
#check @NoIdleLoops.right_not_exact
#check @NoIdleLoops.exact_of_once
#check @NoIdleLoops.small_exact
#check @NoIdleLoops.small_exact_pictures
#check @NoIdleLoops.one_box_exact
#check @NoIdleLoops.exact_iff_undoable
#check @NoIdleLoops.Exact.plays
#check @NoIdleLoops.Exact.shorten
L
go loopskept LoopsKept <<'L'

#check @LoopsKept.no_loops
#check @LoopsKept.SameLoops.comp
#check @LoopsKept.SameLoops.solutions
#check @LoopsKept.same_loops
#check @LoopsKept.rods_keep_loops
#check @LoopsKept.split_keeps_loops
#check @LoopsKept.every_puzzle_keeps_loops
#check @LoopsKept.two_places_fail
L
go stepgraphs StepGraphs <<'L'

#check @StepGraphs.Reading.project
#check @StepGraphs.Reading.lift
#check @StepGraphs.Reading.reach
#check @StepGraphs.Reading.exits
#check @StepGraphs.Reading.neighbours
#check @StepGraphs.Reading.homotopy
#check @StepGraphs.Reading.unique_play
#check @StepGraphs.Strands.merge_sharp
#print axioms StepGraphs.Reading.homotopy
#print axioms StepGraphs.Reading.lift
#print axioms StepGraphs.Reading.unique_play
#print axioms StepGraphs.Strands.merge_sharp
L
go limits UniversalPuzzle PuzzleLimits <<'L'

#check @PuzzleLimits.every_loop_shrinks
#check @PuzzleLimits.two_piece_iff
#check @PuzzleLimits.hidden_work_iff
#check @PuzzleLimits.some_trip_is_long
#check @PuzzleLimits.no_hidden_piece
L
go blind UniversalPuzzle BlindPlay <<'L'

#check @BlindPlay.blind_play
#check @BlindPlay.blind_play_short
#check @BlindPlay.blind_solution
#check @BlindPlay.blind_strategy
#check @BlindPlay.blind_box
#check @BlindPlay.blind_iff_undoable
#check @BlindPlay.solve_blind
#check @BlindPlay.solve_puzzle
#check @BlindPlay.one_list
L
go slideblind SlideBlind <<'L'

#check @SlideBlind.one_program
#check @SlideBlind.sliding_puzzle
L
echo done >> $D/summary.txt

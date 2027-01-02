-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
set_option pp.funBinderTypes true
open UniversalPuzzle in
#check @machine_plays
open UniversalPuzzle in
#check @small_machine
open UniversalPuzzle in
#check @one_box
#check @CircuitBox.box_plays
#check @CircuitBox.stickers_simple
#check @FreeLabels.merge
#check @SwitchCount.sets_need_rules
#print CircuitBox.Simple
#print UniversalPuzzle.Right
#eval (CircuitBox.gates 144 12135, CircuitBox.turnGates 48 3 12)
#check @TwoCopy.two_copies
#check @TwoCopy.written_rules
#check @CompactMachine.compact_machine
#check @CompactMachine.circuit_machine
#check @CompactMachine.every_puzzle

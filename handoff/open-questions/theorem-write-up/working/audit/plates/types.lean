-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PlatePaths
import PlateTurns
import PlateReverse
open PlatePaths
set_option pp.funBinderTypes true
#check @SlidingPlates.sliding_iff
#check @PlateHomotopy.plate_equivalence
#check @PlateHomotopy.fiber_contracts
#check @PlatePaths.every_class
#check @PlatePaths.path_classes
#check @PlatePaths.loop_contracts
#print axioms PlatePaths.every_class
#print axioms PlatePaths.path_classes
#print axioms PlateTurns.stop_blocks_roll
#print axioms PlateReverse.other_assembly

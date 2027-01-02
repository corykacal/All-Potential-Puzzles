-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PlatesOnRods
open PlatesOnRods
example (l : List Nat) (n : Nat) (d : Nat) : l.getD n d = (l.get? n).getD d := by rfl
#check @List.get_of_mem
#check @List.get_mem
#check @List.mem_map
#check @List.length_map
#check @List.mem_filter
#check @List.length_filter_le
#check @PlatesOnRods.choice_some
#check @PlatesOnRods.choice_all
#check @PlatesOnRods.choice_mem
#check @PlatesOnRods.number_inj
#check @PlatesOnRods.number_lt
#check @PlatesOnRods.size_sum
#check @PlatesOnRods.Box.look
#print PlatesOnRods.box

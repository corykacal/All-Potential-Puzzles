import sys
mom='E' in sys.argv[1]
h=open('head.txt').read().replace("MOMENTUM\n",open('mom.txt').read() if mom else "\n")
b=''.join(open(f'Part{c}.lean').read().replace('import Motion\n\n','') .strip()+'\n\n' for c in sys.argv[1])
names="solutions_same box_iff once_at_rest every_turn hook_needed one_clock at_once_iff clock_for_latch solids_and_clock calm_iff late_is_forever no_hurry_iff around_no_hurry".split()
if mom: names+="roll_iff nested filter_iff stops_inside running_start counter_states free_pushes sweep slows_down two_knocks rhythm_no_box".split()
o=h+b+''.join(f'#print axioms SelfMovers.{n}\n' for n in names)
open('SelfMovers.lean','w').write(o)
print([i+1 for i,l in enumerate(o.split('\n')) if len(l)>100])

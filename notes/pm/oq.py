# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys
p='research/open_questions.md'; s=open(p,encoding='utf-8').read()
a='## Travel meters and infinite tests\n\n| Question | What has been established | Next test |\n| --- | --- | --- |\n'
assert s.count(a)==1
row='| [How many meters a ring of positions needs](../proofs/PolygonMeters.lean) | Unfinished. Meters judged one by one need at least m/2 readings for m positions in a ring without a hole, checked by Lean. Two readings are enough when one play moves them all. | (M) Prove in Lean that m/2 readings, rounded up, are enough, and count dials by their positions. |\n'
open(sys.argv[1],'w',encoding='utf-8',newline='\n').write(a+'=====\n'+a+row)

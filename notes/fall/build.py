# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# build.py OUT HEADER PIECES...   puts the file together from the first version on main and the pieces
import sys,re,subprocess
base=open(sys.argv[2],encoding='utf-8').read(); head=open(sys.argv[3],encoding='utf-8').read().strip("\n")
a=base.index("/-!"); b=base.index("-/",a)+2; s=base[:a]+head+base[b:]
e=s.index("end FallCount"); s=s[:e]+"".join(open(f,encoding='utf-8').read().strip("\n")+"\n\n" for f in sys.argv[4:])+"end FallCount\n\n"
for t in ["    have gp' : (c p).z + k < (a p).z := gp\n","    have gq' : ¬ (c q).z + k < (a q).z := gq\n","      have gp' : (c p).z + k < (a p).z := gp\n","        have gp' : (c p).z + k < (a p).z := gp\n"]: s=s.replace(t,"")
names=[n for n in "height_law falls_at_most return_law comes_to_rest rest_low one_end one_direction no_memory sideways release three_to_release three_parts two_part_latch one_at_a_time".split() if re.search(r"(?m)^theorem %s\b"%n,s)]
s+="".join("#print axioms FallCount.%s\n"%n for n in names)
open(sys.argv[1],'w',encoding='utf-8',newline='\n').write(s)

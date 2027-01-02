# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys
s=open("W2.lean",encoding="utf-8").read()
e=s.index("end WholePlates\n"); body=s[:e]; 
parts="".join(open(p,encoding="utf-8").read() for p in sys.argv[2:])
names=["crate_same","crate_single","crate_made","comb_whole","tray_whole","lid_whole"]
open(sys.argv[1],"w",encoding="utf-8",newline="\n").write(body+parts+"end WholePlates\n\n"+"".join(f"#print axioms WholePlates.{n}\n" for n in names))

# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import sys
p='proofs/PlateHandles.lean'
s=open(p,encoding='utf-8',newline='').read()
add=open(sys.argv[1],encoding='utf-8',newline='').read().replace('\r\n','\n')
end="end PlateHandles\n"
assert s.endswith(end)
open(p,'w',encoding='utf-8',newline='').write(s[:-len(end)]+add)

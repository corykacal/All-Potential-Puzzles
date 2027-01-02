# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import io,sys
p='proofs/RoomsAndPages.lean'
s=io.open(p,encoding='utf-8',newline='').read()
i=s.index("/-!"); j=s.index("-/\n",i)+3
s=s[:i]+io.open(sys.argv[1],encoding='utf-8').read()+s[j:]
io.open(p,'w',encoding='utf-8',newline='').write(s)

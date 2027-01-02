# Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
# ins.py PART.lean HEADER.txt [axiom names]: insert the text between --BEGIN and --END before "end PlateHandles", replace the header paragraph
import sys,re
p='proofs/PlateHandles.lean'
s=open(p,encoding='utf-8',newline='').read()
assert '\r' not in s
t=open(sys.argv[1],encoding='utf-8').read().replace('\r\n','\n')
part=t.split('--BEGIN\n')[1].split('--END\n')[0].rstrip('\n')+'\n\n'
end='end PlateHandles\n'
assert s.count(end)==1
s=s.replace(end,part+end)
h=open(sys.argv[2],encoding='utf-8').read().replace('\r\n','\n').strip('\n')
a=s.index('/-!'); b=s.index('-/',a)+2
s=s[:a]+h+s[b:]
for n in sys.argv[3:]:
    line='#print axioms PlateHandles.%s\n'%n
    if line not in s: s=s.rstrip('\n')+'\n'+line
open(p,'w',encoding='utf-8',newline='').write(s)

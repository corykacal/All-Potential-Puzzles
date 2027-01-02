import re,sys
HEAD=open('head.txt').read()
out=HEAD
for f in sys.argv[1:]:
    s=open(f).read()
    i=s.index('universe'); i=s.index('\n',i)+1
    j=s.rindex('end MedianBars')
    out+=s[i:j].rstrip('\n')+'\n'
ax=open('axioms.txt').read()
out+='\nend MedianBars\n\n'+ax
open('MedianBars.lean','w').write(out)

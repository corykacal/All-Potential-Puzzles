import sys
h=open('head.txt').read(); b=open('A.lean').read().replace('import Motion\n','',1)
e=open('extra.txt').read() if len(sys.argv)>1 else '\n'
k=open('known.txt').read() if len(sys.argv)>1 else ''
h=h.replace('EXTRA\n',e).replace('KNOWN\n',k)
open('OneCord.lean','w').write(h+b)
m=open('/root/work/lib/Motion.lean').read()
open('/tmp/cords_x.lean','w').write(m+h+b)
for i,l in enumerate((h+b).split('\n')):
    if len(l)>100: print('long',i+1)

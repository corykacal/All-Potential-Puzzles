from fd import *
import sys
def r(k,*p,lim=200):
    x=solve(k,[(s[0],s[2:]) for s in p],lim)
    if x and x!='timeout':print('   ',x,flush=True)
f=lambda n:' .'*n
for n in (1,2,3,4):
    r(7,'o:0 1'+f(n),'o:2 3'+f(n),'-:4'+f(n+1)+' 5','o:4'+f(n)+' 6')
    r(7,'o:0 1'+f(n),'o:2 3'+f(n),'o:4 5'+f(n),'o:6'+f(n))

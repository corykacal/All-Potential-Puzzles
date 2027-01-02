from fd import *
import sys
def r(k,*p,lim=300):
    x=solve(k,[(s[0],s[2:]) for s in p],lim)
    if x and x!='timeout':print('   ',x,flush=True)
f=lambda n:' .'*n
for n in (1,2,3):
    # D=1,T=2,s=2
    r(8,'o:0 1'+f(n),'-:2'+f(n)+' 3','-:2'+f(n)+' 4','-:5'+f(n)+' 6','-:5'+f(n)+' 7')
    # D=2,T=1,s=2
    r(8,'o:0 1'+f(n),'o:2 3'+f(n),'-:4'+f(n)+' 5','o:4'+f(n)+' 6','o:7'+f(n))
    # D=3,s=2
    r(8,'o:0 1'+f(n),'o:2 3'+f(n),'o:4 5'+f(n),'o:6'+f(n),'o:7'+f(n))
    # D=2,T=2,z=1
    r(8,'o:0 1'+f(n),'o:2 3'+f(n),'-:4'+f(n)+' 5','-:6'+f(n)+' 7','-:4'+f(n)+' 6')
    # D=3,T=1,z=1
    r(8,'o:0 1'+f(n),'o:2 3'+f(n),'o:4 5'+f(n),'-:6'+f(n)+' 7','o:6'+f(n))
    # D=4,z=1
    r(8,'o:0 1'+f(n),'o:2 3'+f(n),'o:4 5'+f(n),'o:6 7'+f(n),'o:'+f(n+1))

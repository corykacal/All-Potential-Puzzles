import sys, time; sys.path.insert(0,'handoff/open-questions/counterexamples/partial/geometry')
from crossbar import *
ax=[('line',1),('line',2)]
for alpha in (Fr(1,2),Fr(3,4),Fr(1)):
    pats=[rect({0:0,1:1},alpha),rect({0:1,1:1},alpha)]
    print('touching example alpha',alpha,'open',compare(ax,pats),'closed',compare(ax,pats,closed=True))
# single pattern in [0,2]^2 at (1,1)
ax=[('line',2),('line',2)]
for alpha in (Fr(1,2),Fr(3,4),Fr(1)):
    pats=[rect({0:1,1:1},alpha)]
    print('hole alpha',alpha,'open',compare(ax,pats),'closed',compare(ax,pats,closed=True))
# wheel with 2 stations x line
ax=[('circle',2),('line',2)]
for alpha in (Fr(1,2),Fr(3,4),Fr(1)):
    pats=[rect({0:0,1:1},alpha)]
    print('wheel2 alpha',alpha,'open',compare(ax,pats),'closed',compare(ax,pats,closed=True))
    pats=[rect({0:0,1:1},alpha),rect({0:1,1:1},alpha)]
    print('wheel2 both alpha',alpha,'open',compare(ax,pats),'closed',compare(ax,pats,closed=True))

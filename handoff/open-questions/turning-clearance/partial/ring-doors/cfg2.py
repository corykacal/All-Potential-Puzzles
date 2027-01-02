import sys
from cfg import cls
# particular sizes
for (c,u,d,v) in [(2,5,3,6),(2,6,3,6),(3,5,3,6),(3,6,3,6),(2,4,3,6),(4,5,3,6),(2,7,4,8),(3,5,4,8),(2,6,2,8),(3,6,4,6)]:
    for cs in (0,1):
        for EF in (0,1):
            R=cls(u,v,c,d,cs,EF)
            print('c',c,'u',u,'| d',d,'v',v,'case',cs,'EF',EF,'stuck classes',len(R),[ (r[0],r[1],len(r[2]),r[2][:3]) for r in R[:4]],flush=True)

# Pinwheels. Second solver for the eight wheel board, with each wheel left open. Run: python pinwheels_eight_check.py
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import pinwheels_check as c
import random
from collections import deque
rows=[['OxxO','post','OOxx','post'],['post','xOxO','post','OOOx'],['OxOO','post','xxOO','post'],['post','xxOO','post','xxOO']];miss='00S 01S 02S 11S 14S 21S 23S 31S 32S 34S 40E'
c.solve(rows,miss,(4,1),(0,0),'new 8-wheel board')
for i in range(4):
    for j in range(4):
        if rows[i][j]!='post':
            r=[list(x) for x in rows];r[i][j]='OOOO';c.solve(r,miss,(4,1),(0,0),f'   wheel {i}{j} always open')
m=set(miss.split());print('filled sides',[((i,j),[x for x in (f'{i}{j}E',f'{i+1}{j}E',f'{i}{j}S',f'{i}{j+1}S') if x in m]) for i in range(4) for j in range(4) if rows[i][j]!='post'])

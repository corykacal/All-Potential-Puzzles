import sys; sys.argv=['x','1','3','3']
exec(open('conn.py').read())
U=[frozenset({0,1}),frozenset({2,3})]
M=allm(2,2,4);R=real(U,U,4);print(len(M),len(R),M-R)
# larger block examples joined by a second relation
import itertools
for W,U,V in [(6,[{0,1},{2,3},{4,5}],[{0,1},{2,3},{4,5}]),(6,[{0,1,2},{3,4,5}],[{0,1,2},{3,4,5}]),(6,[{0,1},{2,3},{4,5}],[{1,2},{3,4},{5,0}]),(8,[{0,1},{2,3},{4,5},{6,7}],[{1,2},{3,4},{5,6},{7,0}]),(6,[{0,1,2,3},{2,3,4,5},{4,5,0,1}],[{0,1,2,3},{2,3,4,5},{4,5,0,1}]),(6,[{0,1},{2,3},{4,5}],[{0,2,4},{1,3,5}])]:
    U=[frozenset(x) for x in U];V=[frozenset(x) for x in V]
    M=allm(len(U),len(V),W);R=real(U,V,W);print(W,len(M),len(R),sorted(M-R)[:3],connected(W,U+V))

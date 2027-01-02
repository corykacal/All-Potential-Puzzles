from hollow_solver import *
def design(m,hole=True):
    A=set();B=set()
    X=range(-2*m,2*m)
    for x in X:
        for y in range(6):
            (A if x>=0 else B).add((x,y,0))
    for y in range(4): A.add((0,y,1))
    for x in range(-2*m,0): A.add((x,0,1));A.add((x,3,1))
    for r in range(m): A.add((-2-2*r,1+r%2,1))
    B.add((-1,1,1))
    for x in X: B.add((x,4,1))
    h=3
    if hole:
        B|={(-1,4,2),(-1,4,3),(-1,5,3)};h=4
    w=(-1,5,2)
    C={(x,y,z) for x in X for y in range(6) for z in range(h)}-A-B-({w} if hole else set())
    return A,B,C
if __name__=='__main__':
    for m in range(1,6):
        P=design(m);assert all(map(connected,P))
        print(m,len(P[0]),len(P[1]),len(P[2]),level(P))
        P=design(m,False);assert all(map(connected,P))
        print('  filled',level(P),'then',level(P[:2]))

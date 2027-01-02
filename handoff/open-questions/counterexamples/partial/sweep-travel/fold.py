from math import asin,acos,sqrt
def act(ls,a):
    lo,hi=0,min(ls)
    for _ in range(200):
        h=(lo+hi)/2
        if sum(l-sqrt(l*l-h*h) for l in ls)<a: lo=h
        else: hi=h
    return sum(asin(h/l) for l in ls)
print([round(act([1]*k,.125),6) for k in(1,2,3)],[round(act([.25]+[1]*k,.125),6) for k in range(4)])

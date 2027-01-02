import sys, itertools; sys.path.insert(0,'../lab')
import every_group_review as r
for n in range(2,7):
    top=n
    while True:
        good=[c for c in itertools.combinations(range(2,top),n-2) if r.good_lengths([0,*c,top])] if top>1 else []
        if good: print(n,'shortest longest length',top,'lists',[[0,*c,top] for c in good][:6],len(good)); break
        top+=1
# which field elements does affine_c3 return?
x,y=r.affine_c3(); slots=[(a,b,c) for a in range(3) for b in range(3) for c in range(3)]
print('x =',slots[x[slots.index((1,0,0))]],' y+1 =',slots[y[slots.index((1,0,0))]],' image of 0 under Y',slots[y[0]])

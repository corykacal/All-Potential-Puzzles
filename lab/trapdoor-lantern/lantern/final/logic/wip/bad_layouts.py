# The checker must refuse damaged layouts: python3 bad_layouts.py GOOD.json
import sys,json,copy; sys.path.insert(0,sys.argv[0].rsplit("/",2)[0] if sys.argv[0].count("/")>1 else ".."); import check as K
L=json.load(open(sys.argv[1])); t=[]
def case(n,f):
    A=copy.deepcopy(L); f(A)
    try: bad,_=K.check(A)
    except Exception as e: bad=["stopped with "+type(e).__name__]
    t.append(bool(bad)); print(("refused " if bad else "ACCEPTED ")+n,"|",bad[:2])
def tooth(A,add):
    for i in range(4):
        for j in range(3):
            for h in range(3):
                if (A["teeth"][i][j]>>h&1)!=add and not(add and (A["teeth"][i][j]|1<<h)==7): A["teeth"][i][j]^=1<<h; return
case("unchanged hardware, hands+1",lambda A:A.update(hands=A["hands"]+1)); case("clicks-1",lambda A:A.update(clicks=A["clicks"]-1)); case("one tooth removed",lambda A:tooth(A,0)); case("one tooth added",lambda A:tooth(A,1))
case("exit moved",lambda A:A.update(exit=(A["exit"]+1)%6)); case("pocket moved",lambda A:A["pocket"].__setitem__(2,(A["pocket"][2]+1)%6)); case("hand path step dropped",lambda A:A["handPath"].pop(4)); case("click path step changed",lambda A:A["clickPath"][3].__setitem__(0,(A["clickPath"][3][0]+2)%6))
case("floor count changed",lambda A:A["report"]["floorHandsMax"].__setitem__(1,A["report"]["floorHandsMax"][1]+1)); case("rim block added",lambda A:A["solid"].__setitem__(1,A["solid"][1]|[1<<q for q in range(6) if not A["solid"][1]>>q&1][0]))
print(sum(t),"of",len(t),"damaged layouts refused")

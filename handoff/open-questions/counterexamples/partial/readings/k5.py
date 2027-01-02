import sys,random,time
sys.argv=['x','none']; from itertools import combinations as C
src=open('handoff/open-questions/counterexamples/lab/test_one_reading_cases.py').read(); exec(src[:src.index("if sys.argv[1:2]")])
rnd=random.Random(7); t=time.time(); num=bad=0
while time.time()-t<150:
    al=list(C(range(5),2)); E=rnd.sample(al,rnd.randint(4,10))
    if len(dist({v:{a+b-v for a,b in E if v in(a,b)} for v in range(5)},0))<5: continue
    F=[x for x in C(range(5),3) if all(e in E for e in C(x,2))]; T=rnd.sample(F,rnd.randint(0,len(F)))
    a,b=classwise(5,E,T); num+=1; bad+=not a
    assert a==b,(E,T)
print("5 states random",num,"not block",bad)

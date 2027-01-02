import sys,pickle; sys.path.insert(0,".."); from solve import *
b=Box(); seen=set()
for cup,f,L,ss,i in pickle.load(open("/tmp/res15.pkl","rb")):
    if cup>=2 and i not in seen and f>=25:
        seen.add(i); print(cup,f,L,ss,i); print(show(b.masks(i)))

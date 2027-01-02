from six2 import *
from collections import Counter
import six2
def allsols(w1,w2):
    import io
    out=run(w1,w2); return out
r=run((0,1),(2,3))
# redo with full list
def full():
    global run
    src=open('six2.py').read().replace('sols[:6]','sols')
    ns={'__name__':'x'}; exec(compile(src,'s','exec'),ns); return ns['run']((0,1),(2,3))
n,e,k,s=full()
print(n,e,k,Counter(x[0] for x in s))
def count_ends():
    pass

"""corrections in notes other than index/known.md; run from the checkout"""
def sub(p,pairs):
    t=open(p,encoding='utf8').read()
    for a,b in pairs:
        assert t.count(a)==1,(p,a[:60],t.count(a)); t=t.replace(a,b)
    open(p,'w',encoding='utf8').write(t)
sub('research/universal/crossbar_tolerance.md',[
 ("answers a related question for discs. While the clearance grows,","answers a related question for parts whose gaps are smooth functions of the position, such as discs. While the clearance grows,"),
 ("The theorem above gives a size below which nothing changes for crossed bars,","The gap between two bars with flat sides is not smooth at their corners, so the rule does not apply to them as it stands. The theorem above gives a size below which nothing changes for crossed bars,"),
 ("[Kinematic Tolerance and the Topology of Configuration Space](https://cs.nyu.edu/~ed1/papers/path.pdf), 2007. For some positive tolerance slightly smaller shapes keep a nearby configuration space. Uniformly shrunk and grown shapes bound the rest, and small bumps can cut off islands. It gives no size and no statement for many bars.",
  "[Kinematic Tolerance and the Topology of Configuration Space](https://cs.nyu.edu/~davise/papers/path.pdf), 2007. For some positive tolerance slightly smaller shapes keep a nearby configuration space and nearby paths (Theorems 2.1 and 3.1). The uniformly shrunk shapes are the worst case, so the tolerance can be computed by comparing two drawings (2.3, 2.4, 3.2 and 3.3). Theorem 4.4 treats any number of flat parts with errors of both signs, if edges keep their directions nearly and touching parts can always move apart. It gives no number. Small bumps can cut off islands."),
])
sub('research/background/motion.md',[
 ("and four always suffice ([Czyzowicz, Stojmenovic and Urrutia](https://www.matem.unam.mx/~urrutia/online_papers/IMMOB.pdf)).",
  "and four always suffice ([Czyzowicz, Stojmenovic and Urrutia](https://www.matem.unam.mx/~urrutia/online_papers/IMMOB.pdf)). Six points hold any polyhedron in space (Theorem 4.1 there)."),
])

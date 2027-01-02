s=open('out_main.md').read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:60]); s=s.replace(a,b)
rep(" [Schwartz and Sharir](https://www.math.tau.ac.il/~michas/ss2.pdf) give finite maps for all rigid motions. [Davis]"," [Schwartz and Sharir](https://www.math.tau.ac.il/~michas/ss2.pdf) give finite maps for all rigid motions, and [Davis]")
rep(" gives computable tolerances that keep configuration spaces and paths close. [Dong and Pokorny](https://arxiv.org/abs/2309.01224) treat escape as a bottleneck problem and estimate it by sampling."," computable tolerances that keep configuration spaces close.")
rep(" With positions that result from assembly the largest parts need not be the worst case (`toleranced_assembly` in the [index](../../index/known.md))."," If positions result from assembly, the largest parts need not be the worst case (`toleranced_assembly`).")
rep(" Start and goal are fixed positions here."," Start and goal are fixed positions.")
rep(" Shrinking touching pieces one by one is wrong because it opens a slit at their seam."," Shrinking touching pieces one by one would open a slit at their seam.")
rep("The more","The more") if "The more" in s else None
rep("Always open the unopened neighbor with the smallest threshold, as in a shortest-path search with \"largest\" in place of \"sum\".","Always open the neighbor with the smallest threshold, as in a shortest-path search with \"largest\" for \"sum\".")
open('out_main.md','w').write(s)

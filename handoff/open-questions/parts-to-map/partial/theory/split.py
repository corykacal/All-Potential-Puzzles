s=open('parts_to_map.md').read()
def rep(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a[:50]); s=s.replace(a,b)
rep("([CGAL manual](https://doc.cgal.org/latest/Nef_3))","([CGAL manual](https://doc.cgal.org/Manual/latest/doc_html/cgal_manual/Nef_3/Chapter_main.html), section on the local pyramid)")
rep("Ten blocks with 0.5 mm gaps can have room for an eleventh way to stand. The rounded design has not.","Nine blocks in one lane collect ten gaps. When these add up to a cell, the blocks can stand where the grid says they cannot.")
rep("If a tight design was pulled in evenly by c, water filling with cap c returns it exactly.","If a tight design was pulled in evenly by c, and c lies below its first positive g(A), water filling with cap c returns it exactly.")
rep("The type of F_e changes at most at the finitely many values g(A). For rational data these are rational.","The type of F_e changes at most at the finitely many values g(A), which are rational for rational shapes.")
rep("For boxes take C a cube.","The insides of parts never overlap in the limit unless they overlap before it, so the union is closed. The rooms found in this way need not grow one by one, but (1) and (2) hold and e* is one of the values g(A). For boxes take C a cube.")
rep("Then z - xy = (b - c)x(x-1)... is negative exactly for c > b.","Then z - xy = (x - 1)(2 - x)(c - b), which is negative beyond the walls exactly for c > b.")
rep("A design that is exactly tight sits at e* for its own start.","A solvable design whose start leaves no play at all sits at e* itself.")
rep("[Kinematic caging](https://arxiv.org/abs/2309.01224) treats escape as a bottleneck problem by sampling.","[Dong and Pokorny](https://arxiv.org/abs/2309.01224) treat escape as a bottleneck problem and estimate it by sampling.")
i4=s.index("## 4. Size"); ie=s.index("## Earlier work"); inc=s.index("## Not covered")
main=s[:i4]; rest=s[i4:ie]
rest=rest.replace("## 4. Size","## 1. Size").replace("## 5. Parts that turn","## 2. Parts that turn").replace("## 6. Fewest moves","## 3. Fewest moves").replace("**Theorem 5.**","**Theorem 4.**").replace("**Theorem 6 (boxes).**","**Theorem 5 (boxes).**")
main=main.replace("(section 6)","([limits](parts_to_map_limits.md))")
main=main.replace("It then treats printed parts with gaps, the gaps at which a puzzle changes, size, fewest moves, and parts that turn. Every proof","It then treats printed parts with gaps and the gaps at which a puzzle changes. [A second note](parts_to_map_limits.md) treats the size of the map, parts that turn and fewest moves. Every proof")
main+="""## Earlier work

[Schweikard and Schwarzer](https://research.uni-luebeck.de/en/publications/detecting-geometric-infeasibility/) search one component of a plane arrangement exactly for sliding assemblies with many parts, and prove that parts cannot be removed. Only the abstract was read. [Schwartz and Sharir](https://www.math.tau.ac.il/~michas/ss2.pdf) give finite maps for all rigid motions. [Davis](https://cs.nyu.edu/~ed1/papers/path.pdf) gives computable tolerances that keep configuration spaces and paths close. [Dong and Pokorny](https://arxiv.org/abs/2309.01224) treat escape as a bottleneck problem and estimate it by sampling. A short search found no earlier result for the corollary with all holes, the certified tight version, or the interval for uneven errors.

## Not covered

Forces, friction and bending. Water filling can leave a tiny step where the intended design had two walls in line.
"""
head="""# Parts to map: size, turning and fewest moves

This note continues [the puzzle that a set of parts makes](parts_to_map.md) and uses its words. F is the set of legal positions of n loose parts next to a fixed part 0, T(x) the set of small motions at x, and F_e the legal set when every face is pulled in by e. Every proof is written and has had no second reading.

"""
tail="""## Not covered

No useful bound is given for the number of classes in the component of the start, which is what a program pays for. Section 2 gives no rate for h. A short search found no earlier result of the kind of the curved surface at the end.
"""
open('out_main.md','w').write(main); open('out_limits.md','w').write(head+rest+tail)

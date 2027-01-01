# Two projective planes sharing a triangle

**Nineteen triangles and 27 edges are simultaneously minimal** for a finite abstract simplicial complex whose first integral homology contains $(\mathbb Z/2)^2$. At 19 triangles the triangles and their subfaces form, up to isomorphism, two six-vertex projective planes sharing exactly one closed triangle. This realizes the infinite dihedral group. Two loops each contract on the second traversal, yet their product has infinite order.

The two claims about edges and triangles, including the equality case, have an elementary proof below. The independent minimum of nine vertices also follows from [Govc et al., Theorem 4.8](https://arxiv.org/pdf/2511.02586#page=20). The abelianizations of the groups listed for connected complexes on at most eight vertices have cyclic torsion. Disconnected examples would need at least six vertices per component contributing torsion. [Their Theorem 5.1](https://arxiv.org/pdf/2511.02586#page=23) includes the infinite dihedral group on nine vertices.

## A discrepancy worth checking

For simplicial complexity as defined in [Babenko, Balacheff and Bulteau, Definition 2.1](https://arxiv.org/pdf/1501.01173#page=6), the proof gives
$$
\kappa((\mathbb Z/2)*(\mathbb Z/2))=19.
$$
Indeed, abelianization gives the required subgroup in every realization. Conversely, identifying a closed triangle of each of two projective planes gives the free product by van Kampen. The construction is the one following their equation (2.1).

[Example 1 in that preprint](https://arxiv.org/pdf/1501.01173#page=7) and [Babenko, Example 4.3](https://www.mathnet.ru/php/archive.phtml?jrnid=rm&option_lang=eng&paperid=10232&wshow=paper) report bounds of 17 to 18. The claimed upper bound conflicts with the argument below under the printed simplicial definition. Each vertex pair supports at most one edge and each triple at most one triangle. The cited [Bulteau manuscript](https://hal.archives-ouvertes.fr/hal-01168493) could not be inspected. The source of the discrepancy and historical priority remain open here.

For instance, identifying two adjacent triangles in two six-vertex planes might seem to save a second face. But both graphs are complete. The four identified vertices also share the other diagonal. If only those two faces coincide, the intersection is a disk plus an edge joining opposite corners, so the contractible-intersection argument no longer applies. This illustrates a pitfall independently of any proposed witness in the literature.

## Three patches with one boundary

Take the integer triangle boundary matrix. Its cokernel has the same torsion as first homology since the remaining quotient is the free abelian image of the edge boundary. The rank drop from $\mathbb Q$ to $\mathbb F_2$ counts even nonzero Smith factors, hence is at least two. Keep a maximal rationally independent set of columns as in the [one-plane argument](third_row.md#reduce-to-independent-columns). Rational rank stays fixed and binary rank cannot increase. There are two independent binary cycles $A,B$ in the retained triangles.

Work only with their union and its subfaces. All triangle boundaries are rationally independent and every edge has at least two incident triangles. In any connected component of any nonzero binary cycle write $v,e,f$ for its counts. The dimension of the graph cycle space gives
$$
2e\le3f,\qquad f\le e-v+1,\qquad e\le\binom v2.
$$
Hence $e\ge3(v-1)$, $v\ge6$ and $f\ge2(v-1)\ge10$.

Assume the union has at most 19 triangles. Each cycle is connected and any two nonzero cycles meet in a triangle. Color the triangles by the three nonempty sets $A\setminus B$, $B\setminus A$ and $A\cap B$. Each pair of colors forms a binary cycle. The three colors therefore have the same binary boundary, which equals the set of odd-degree edges of the union. It is nonempty since otherwise the colors give three disjoint cycles.

Write $v,e,f$ now for the connected union. The same counts give
$$
s=3f-2e\le\min\left\{\binom v2-3(v-1),\, f-2(v-1)\right\}\le5
$$
by using the first bound up to seven vertices and the second thereafter. The common boundary is an even graph with at most $s$ edges. It must be a single polygon of length $b=3,4$ or $5$, since two edge-disjoint circuits would require six edges. Also $s-b$ is even. For $b=4,5$ we have $s=b$, so each polygon edge occurs exactly once per color. Every other edge belongs to just one color and occurs twice.

Each color with its subfaces is a connected patch. Any component away from the polygon would be a binary cycle disjoint in triangles from the cycle formed by the other two colors. For a patch with $w$ vertices, $a$ edges and $t$ triangles, put
$$
u=3t-2a+b\ge0,\qquad \chi=w-a+t\le1.
$$
The first bound counts edge incidences and the second uses rational independence, hence vanishing second homology. At most one patch has $\chi=1$. Such a patch has zero first rational homology and fills the oriented polygon rationally. Subtracting two such fillings would contradict independence. We have
$$
t=2w-b-2\chi+u,\qquad a=3w-b-3\chi+u.
$$

## The three possible polygons

Select two patches with $\chi\le0$. For $b=3,4$ each needs $w\ge6$, since $3w-b\le a\le\binom w2$ and $w\ge b$.

**Triangle.** The two patches need at least nine triangles each, so the only possibility is $9+9+1$. Equality forces both larger patches to have $w=6$, $a=15$, $\chi=u=0$. The small patch fills the polygon by one triangle. The two complete graphs cannot share a fourth vertex. Its three edges to the polygon would each have degree at least four, giving $s\ge3+6$. Thus the union has nine vertices and 27 edges.

**Quadrilateral.** The counts are at least $8+8+2$. Since $s=4$ forces $f$ even, these counts are exact. Both larger patches have six vertices and 14 edges, hence use at least one polygon diagonal each. The two triangles in the third patch share a diagonal as well. Only two diagonals exist and neither can be reused.

**Pentagon.** Here $s=5$ forces $v=8$, $f=19$, and each patch has $u=0$. Put $c=w-5$. Summing the triangle counts gives
$$
19=15+2\sum c-2\sum\chi.
$$
The three vertices outside the polygon give $\sum c\ge3$ and $\sum\chi\le1$. Thus $\sum c=3$ and the characteristics are $0,0,1$.

For a patch of characteristic zero with $c=0,1,2$, the respective minimum numbers of diagonals needed are at least $5,3,1$. The first two bounds follow from $a=10,13$ respectively. For the third, suppose all diagonals are absent. At most five triangles use two polygon vertices because each uses a distinct polygon edge. None uses three. Thus at least four of the nine triangles would use the edge between the two outside vertices, impossible.

If one of the two patches has $c=0$ it consumes all five diagonals, forcing the other to have $c=3$. The patch of characteristic one then has $c=0$ and needs seven edges including two diagonals. Otherwise the two outside counts are $(1,1)$ or $(1,2)$. The first requires six diagonals. In the second case the remaining patch again needs two diagonals, for a total of at least $3+1+2=6$. This excludes the pentagon.

## Equality and the edge bound

Restore the shared triangle to each nine-triangle patch. Each edge now meets two triangles, so each vertex link is a simple 2-regular graph on five vertices, a pentagon. Each closed connected surface has Euler characteristic one and is a projective plane.

There is just one such plane even with the three shared vertices specified individually. The other triangles on the three marked edges have distinct third vertices, since a repetition would create a 3-cycle in a pentagonal link. After naming these three vertices, each marked link contains a prescribed path of length three. The fifth vertex completes it uniquely. All ten triangles meet the marked triangle by inclusion-exclusion, $3\cdot5-3\cdot2+1=10$. This proves uniqueness of the union. At 19 triangles there is no budget for triangles discarded in the reduction.

For the edge bound suppose instead that there are at most 26 edges with no initial limit on triangles. The chosen union is connected since two separate components cost at least 30 edges. If $v\ge8$ then $f\le e-v+1\le19$. If $v\le7$ then $f\le\binom{v-1}2\le15$. In either case the preceding classification requires 27 edges, a contradiction.

## Reproduce the count check

This separate Python check enumerates relaxed integer counts, without generating complexes. It uses $6\le v\le10$ from $f\ge2(v-1)$ and $1\le t\le17$ since the other two patches are nonempty. The variable $h$ counts repeated uses of edges outside the polygon across patches. Thus the sum of the diagonal lower bounds $d$ cannot exceed the available diagonals plus $h$. Two patches sharing at least $r$ vertices must account for all $\binom r2$ possible pairs by common edges or edges missing in at least one patch.

~~~python
from itertools import combinations, combinations_with_replacement

def K(n):
    return n*(n-1)//2

def patches(v, b):
    for w in range(b, v+1):
        for t in range(1, 18):
            for a in range(w+t-1, min(K(w), (3*t+b)//2)+1):
                # w vertices, a edges, t triangles, x Euler characteristic
                d = max(0, a-b-K(w)+K(b))
                if b == 5 and w == 7 and t >= 8:
                    d = max(d, 1)
                yield (w, a, t, w-a+t, d)

left = set()
for v in range(6, 11):
    for b in (3, 4, 5):
        for group in combinations_with_replacement(patches(v, b), 3):
            W, A, T, X, D = zip(*group)
            f = sum(T)
            if f > 19 or sum(W) < v+2*b or X.count(1) > 1:
                continue
            for e in range(v+f-1, min(K(v), (3*f-b)//2)+1):
                s = 3*f-2*e
                h = sum(A)-e-2*b
                if (s-b)%2 or h < 0 or sum(D) > K(b)-b+h:
                    continue
                if any(K(max(b,W[i]+W[j]-v)) > b+h+K(W[i])-A[i]+K(W[j])-A[j]
                       for i,j in combinations(range(3),2)):
                    continue
                left.add((v,e,f,b,group))
assert left == {(9,27,19,3,((3,3,1,1,0),(6,15,9,0,0),(6,15,9,0,0)))}
~~~

## A nine-stage physical program

Use two copies of the [six-stage plane](third_row.md#the-physical-programs) sharing triangle $014$. Repeat the five cost rows on the new vertices by projecting each to its counterpart. Add three rows of cap three, one per original private vertex. A row charges three for that vertex and one per new vertex. These rows forbid mixing private vertices from opposite copies, so the supported sets are exactly the union of the two complexes. This Python check compares all 512 supports.

~~~python
from itertools import combinations

facets = "014 015 023 025 034 123 124 135 245 345".split()
A = [frozenset(map(int, t)) for t in facets]
image = (0, 1, 6, 7, 4, 8)
B = [frozenset(image[x] for x in t) for t in A]
parts = set(A+B)
assert len(parts) == 19
edges = {frozenset(e) for t in parts for e in combinations(t, 2)}
assert len(edges) == 27

rows = ("212010", "200112", "120210", "021012", "002211")
back = (0, 1, 2, 3, 4, 5, 2, 3, 5)
for bits in range(512):
    S = {i for i in range(9) if bits >> i & 1}
    passes = all(sum(int(r[back[i]]) for i in S) <= 4 for r in rows)
    passes &= all(3*int(x in S)+len(S & {6,7,8}) <= 3 for x in (2,3,5))
    assert passes == any(S <= t for t in parts)
~~~

In the [stable three-dimensional construction](stable_diagrams.md#a-weighted-construction), divide the costs by their row cap $b$ and set the normalized allowance to $1+1/(2b)$. With horizontal control $c=1/2$ this uses nine travel limits in all. Translate the prescribed fixed-orientation solid or point between fixed endpoints, meeting the horizontal and projected total-variation limits. Contact, reversals and waiting are allowed. The loops above vary **whole successful timed motions** continuously in the uniform metric. This is an ideal motion-space result. Row optimality and physical trials remain open.

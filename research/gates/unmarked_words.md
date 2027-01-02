# Which gate am I holding?

Two eight-setting puzzles have **the same number of solution components at every budget**. This remains true if a recorder logs every relative turn, every repeat, every switch price and both end charges. No single permutation of their settings preserves the distances. At budget 23 a small modification to the rules gives one puzzle two solutions and the other none.

There are two separate issues. An observer who forgets the setting names can still test equality at all budgets by a finite calculation. A designer who wants to *create* this ambiguity can use arrangements with the same cyclic pair counts. In the family below the pair counts are exactly what the observer can recover from a single travel meter, even without the recorder.

There is a second surprise. [Allowing half steps](#half-steps-reverse-the-ranking) can reverse which of two mechanisms needs fewer handles. This happens with all labelled travel costs fixed for each mechanism. The difference in handles can be made arbitrarily large while the two unlabelled budget profiles remain identical.

## Try the hidden ring

Draw eight positions in a circle, numbered 0 through 7. Mark either $\{0,1,2,5\}$ or $\{0,1,3,4\}$. Give the player a rail with [isolated crossing settings](../travel/return_words.md#reduced-words-and-their-prices). The player crosses the middle gate forward, optionally goes back and crosses again, and finishes the rail with the controls reset. Retracing the same passage immediately cancels. Score the minimum travel of the resulting reduced word.

* Moving the rail costs two plus the number of crossings.
* The first and last positions each cost five if marked and seven otherwise.
* Switching to a neighbor costs four. Switching to any other distinct position costs six.

The challenge is to finish with **three different marked positions** in order at a total cost at most 23. This is a condition on the reduced word. A momentary extra excursion that is later cancelled cannot count as one of the positions.

The first ring allows 0, 1, 2 or the reverse. The second has no run of three marked positions. Both rings have four single-crossing families at cost 13 and four more at 17. Both admit ten reduced triples at 23. Each such triple starts and ends at marked positions and makes two neighboring moves. The challenge additionally checks the middle position and distinctness.

**Physical rule.** Use $n$ edge handles and $n$ private handles, each with stroke one, for an $n$-cycle with $s$ marks. At position $i$ lift the handles for the two incident edges. On the private handles begin with the mark pattern and toggle just bit $i$. The outer rooms allow the entire unit box, and the gate requires one of these exact patterns. Start and finish with all handles down. All unit prices including the rail price are one. These settings give reset distances $s+1$ and $s+3$. A switch changes two private bits and either two or four edge bits. This derives the rules for $n=8,s=4$ without a separate toll counter.

## Forgetting names at all budgets

Use the [return theorem](../travel/return_words.md#proof-using-a-tree-of-rooms). At each budget the play space deforms to a discrete set of reduced words. Each component persists once born. Discard all labels and retain the inclusions of spaces up to natural homotopy equivalence. In this model **counts at all budgets are a complete invariant**. Necessity follows by taking components. For sufficiency, inclusion-exclusion on any finite budget box recovers the number of words born at each vector of prices. More explicitly, order the finitely many distinct birth vectors of both gates in the box by increasing sum. At each vector subtract the already known births strictly below it in the product order. Match equal-price words bijectively once and for all. Their inclusions then agree.

Here is a finite bound on the necessary comparison. For each gate with $k$ settings put $r_i=d(0,i)$, use rail price $P$ and write $X^c$ for a monomial with exponent vector $c$. Let

$$
v_i=X^{r_i},\qquad M_{ii}=0,\qquad M_{ij}=X^{P+d(i,j)}\quad(i\ne j).
$$

The birth series is

$$
F=X^{3P}v^\top(I-M^2)^{-1}v .
$$

Expanding in even powers of $M$ counts odd numbers of crossings, excluding adjacent repetitions. Every nonempty block of switches costs positive travel, so only finitely many terms contribute in any bounded box. Ordinary polynomials after scaling suffice for rational prices. For real prices the same argument uses finite sums of formal monomials and locally finite series with nonnegative exponent vectors.

For two gates with $k,l$ settings let $P_*,R,D$ be coordinatewise upper bounds on both rail prices, all reset distances and all switch distances. It suffices to compare counts on the box from zero through

$$
U=3P_*+2R+2(k+l-1)(P_*+D).
$$

Indeed the determinant of $I-M^2$ has constant term one and exponent vectors bounded by $2k(P_*+D)$. Its cofactors cost at most $2(k-1)(P_*+D)$. Clearing both denominators in the difference of the series therefore produces a finite numerator supported in the box. Agreement of births there forces all numerator coefficients there to vanish. This proves global equality. For rational prices the comparison can be made on the scaled integer grid. With arbitrary exact prices only the union of birth vectors inside the box needs checking. This size bound need not be efficient.

## What one meter recovers from a ring

Keep $n$ and $s$ fixed. For a marking $S$ let

$$
c_j(S)=|\{i\in S:i+j\in S\}|,\qquad j\in\mathbb Z/n.
$$

**Theorem.** The two rings have equal counts at all budgets if and only if their $c_j$ agree. When they agree there is a bijection of reduced words preserving every signed displacement modulo $n$ and both end charges separately. This includes the information about exactly which positions in the word are equal. The bijection need not come from relabeling the ring.

For the easy direction fix a sequence of signed displacements and let $j$ be its total. Among the $n$ possible starts, the numbers with both ends marked, one specified end marked alone, or neither end marked are $c_j$, $s-c_j$ for each choice of end, and $n-2s+c_j$. Match starts separately for each such record. The two example rings have the same sequence $(4,2,1,2,2,2,1,2)$. Any distance-preserving permutation must preserve the cycle of short switches, so it is a rotation or reflection. No such permutation turns a run of three marks into a pattern without one.

For the converse let $A$ denote the adjacency matrix of the cycle, $J$ the all-ones matrix, $z$ the indicator of the marks, and $t$ the travel variable. The transfer matrix and reset column are

$$
M=(t^5-t^7)A-t^7 I+t^7 J,\qquad
v=t^{s+3}\mathbf1+(t^{s+1}-t^{s+3})z.
$$

Write $w_m=z^\top A^m z$. In the difference between the two birth series, every term involving $J$ or the constant part of $v$ cancels. This follows from $AJ=JA=2J$ and $z^\top\mathbf1=s$. Put $a=t^5-t^7$ and $b=t^7$. The remaining difference is

$$
t^3(t^{s+1}-t^{s+3})^2
\sum_{m\ge0}\Delta w_m
\sum_{\substack{h\ge m\\h\ \mathrm{even}}}
\binom hm a^m(-b)^{h-m}.
$$

The leading degree and coefficient of the inner sum are

| $m$ | Degree $q_m$ | Coefficient $e_m$ |
|---|---:|---:|
| even | $5m$ | $1$ |
| odd | $5m+7$ | $-(m+1)$ |

All these degrees are distinct. The least degree with $\Delta w_m\ne0$ cannot cancel. Consequently **the first distinguishing budget is $3+2(s+1)+q_m$**, and the signed difference in component counts there is $e_m\Delta w_m$. In particular even numbers of switches can reveal odd walk moments. Comparing $0123$ against $0124$ on eight positions first gives four fewer components at 25.

On the cycle $w_m=\sum_{i=0}^m\binom mi c_{m-2i}$. For $1\le m\le\lfloor n/2\rfloor$ the two outer terms give $2c_m$ and the others use earlier indices up to sign. Thus the moments recover every $c_j$, proving necessity. For the first difference it suffices to check $m=1,\ldots,n$. A mismatch occurs by $\lfloor n/2\rfloor$ if any occurs, and all indices beyond $n$ have larger leading degree.

The same leading-degree argument works on any two simple $d$-regular graphs of the same order with equal reset classes of sizes $s,n-s$, reset prices $r<R$ and two switch prices $u<v$. Edges get the lower price. Use $a=t^{P+u}-t^{P+v}$ and $b=t^{P+v}$. For $0<v-u<2(P+u)$ the degrees $m(P+u)$ for even $m$ and $m(P+u)+P+v$ for odd $m$ are distinct. The common leading factor now has degree $3P+2r$. Equality at all budgets is equivalent to equality of the marked-subset walk moments. One realization uses the same edge and private handles as before on a $d$-regular graph with $d\ge1$, giving $r=s+d-1,R=s+d+1,u=2d,v=2d+2$.

## A different disguise that costs eight extra handles

Here the reset distances are all three. Label the sixteen positions by $(i,j)$ modulo four. Lift exactly three handles per crossing, using unit strokes and unit prices.

* **Rows and columns.** Press the row, the column and a private handle. This uses 24 handles.
* **Triangles.** There is a handle for every translate of $\{(0,0),(1,0),(1,1)\}$. Press the three whose translates contain the position. This uses 16 handles.

In each construction two positions either share one handle or none. Short switches cost four and long switches cost six. Each position has six short and nine long options. For every prescribed sequence of short and long switches with $u$ short and $v$ long, $u+v$ even, the number of reduced words is $16\cdot6^u9^v$. Each costs $9+5u+7v$. These two gates therefore agree at every budget.

**Why their handle counts must differ.** Require binary settings, unit stroke and unit price per coordinate, with the reset and switch distances just given. The support of a handle forms a clique in the graph of short switches. Every edge belongs to exactly one such clique. In the row graph, each clique on two or more cells lies in one row or one column. In a line of four, each cell has at most two handles available for this line because it must also connect in the perpendicular direction. If a handle covers three cells, the fourth needs three separate handles to reach them without duplicating an edge. If all handles cover at most two cells, every cell needs three. Thus the entire line uses one common handle. Every cell now has a row and column handle and must have a private third one. This forces 24.

In the triangle graph, short differences are $\pm(1,0),\pm(0,1),\pm(1,1)$. The six neighbors of a position induce a six-cycle, as can be checked by subtracting these six vectors. Hence no clique exceeds three. The 48 edges need at least 16 handles. The construction attains this. The conclusion counts nonconstant binary coordinates. For example, if stroke two is permitted, the row construction can absorb eight private handles. Extend each row handle to two on its diagonal cell and each column handle to two on the cell just below its diagonal. This supplies the missing unit on eight different cells and leaves all pairwise coordinate minima unchanged. Sixteen coordinates now suffice.

## Half steps reverse the ranking

Keep the two full distance tables, including every distance to the zero reset. The minimum number of handles changes with the available strokes. Here binary and integer refer to allowed positions in the gate. The outer rooms still allow continuous movement. The price of a stroke is its length.

| Crossing positions allowed per handle | Rows and columns | Triangles |
|---|---:|---:|
| 0 or 1 | 24 | 16 |
| Nonnegative integers | 16 | 16 |
| Nonnegative half-integers | 15 | 16 |
| Arbitrary nonnegative reals | 15 | 16 |

For two settings $i,j$ the sum of their coordinatewise minima is $(6-d(i,j))/2$, equal to one for a short pair and zero otherwise. Thus the positive support of any coordinate is still a clique. In the triangle graph at least sixteen coordinates are required just to cover the 48 short pairs, at most three per support.

In the row graph call a coordinate shared if at least two cells use it. It belongs to one line, either a row or a column. All other used coordinates are private to one cell. At each cell the total on shared coordinates of either incident line is at least one, from its overlaps within that line, and at most two since the other line also needs one. Call the incidence **active** if this total exceeds one.

**Line bound.** A line with $h$ shared coordinates has at most $h$ active incidences with one possible exception. It may use three coordinates, have four active incidences and have a cell with line total strictly between one and two. Such an exception requires a nonintegral position.

To prove this, subtract the minimum in each coordinate across the four cells. Write $b$ for the sum subtracted. Every pair now has overlap $\alpha=1-b\ge0$. If $\alpha=0$, all residual supports are disjoint across cells, giving at most $h$ active incidences. Otherwise each residual coordinate misses some cell, yet all six pairs must be covered. Two proper subsets of the four cells cannot cover every pair, so only $h=3$ needs examination.

Three proper supports covering all pairs must include at least two distinct triples. With just two distinct triples, the remaining support must cover the two omitted cells together. If it is just that pair, each of the other two cells must overlap each omitted cell by $\alpha$ in its unique available coordinate. Thus the two cells common to the triples would overlap by at least $2\alpha$, impossible. We are left with three distinct triples. They share one central cell. Each pair of other cells occurs together in a single triple and must have residual levels at least $\alpha$ there. At the center truncate the three levels to $\alpha$. Every pair of these truncated levels sums to $\alpha$ by overlap with the other cells. Hence all three are $\alpha/2$ even before truncation. The center total is $b+3\alpha/2=1+\alpha/2$, strictly between one and two.

**Global bound.** Suppose there are $R$ exceptional rows and $C$ exceptional columns. Charge one coordinate for each active incidence and one private coordinate for each cell with neither incidence active. This gives $16$ plus one per doubly active cell, before subtracting $R+C$ by the line bound. If both $R,C$ are positive, at least $RC$ cells are doubly active, so the count is at least $16+RC-R-C\ge15$. If only rows are exceptional, each exceptional center has either a second active incidence or a private coordinate to supply its missing weight. These distinct cells supply the extra charges needed to reach 16. The same argument applies to columns alone. With integer strokes no exception is possible.

**Fifteen suffice.** Use row zero and column zero as the two exceptional lines. On each, a coordinate corresponds to each pair of the three noncentral cells. Give those two cells level one and the center level one half. Each of the six ordinary lines gets one shared coordinate at level one. On the remaining $3\times3$ square, raise each ordinary row handle to two on its diagonal cell and each ordinary column handle to two on the next cell cyclically below the diagonal. Give the last three cells private unit handles. This uses $6+6+3=15$ coordinates. Each cell has total three, each pair in one line has overlap one and every other pair has overlap zero. The [generator](../../lab/unmarked_words.py) provides both compressed assignments with `--grids --model`.

## Why the ninth crossing is decisive

Suppose a recorder can report which crossings are equal and each successive switch price, with no permanent names across plays. It sees identical counts through seven crossings in the two sixteen-setting designs. **Nine crossings at budget 49 distinguish them.** Demand four distinct settings $a,b,c,d$ in this pattern

$$
a\,b\,c\,d\,a\,c\,b\,d\,a .
$$

At 49 all eight switches must be short. This word tests every pair among the four settings. There are $8\cdot4!=192$ choices in the row design and zero in the triangle design.

Here is a direct minimality proof. In both graphs every vertex has six neighbors and every pair of distinct vertices has exactly two common neighbors. This follows by counting row and column intersections, or differences among the six vectors above. Turn the equality pattern into one vertex per distinct setting and an edge per successive pair. Assigning distinct positions to the vertices with all recorded prices can be counted by expanding long switches as one minus adjacency on distinct vertices. Enforce distinctness by inclusion-exclusion on equalities. The resulting terms count ordinary adjacency-preserving maps from graphs obtained by deleting edges and identifying vertices. A loop gives zero. Repeated edges can be merged for these counts.

No term from seven or fewer crossings can contain a $K_4$. There are at most six edge occurrences. To have a $K_4$ all six would have to be retained and traverse its edges once each, which is impossible because four vertices have odd degree. In any simple graph with at most six edges and no $K_4$, every connected component has a vertex of degree at most two. A component with minimum degree three would need exactly four vertices and all six edges.

Eliminate such a vertex. An isolated vertex gives a factor of sixteen and a leaf gives six. With two distinct neighbors the number of choices for its image is two when their images differ and six when they coincide. This gives twice the count after deletion plus four times the count after deletion and identification of those two neighbors. Edge count decreases so the same argument applies recursively. All pattern counts agree. Nine is the next possible odd length, and $9+8\cdot5=49$ is the minimum price at that length.

## An unbounded reversal

Make $m$ disjoint copies of either sixteen-setting design, each on its own handles. A position activates only the handles of its copy. Every switch across copies costs six. In either design there are six short and $16m-7$ long choices at each step, so the two budget profiles still agree. No positive coordinate can be used in two different copies because their pairwise overlaps must be zero. Thus the exact handle counts add. The rows and columns require **$8m$ more binary handles** and **$m$ fewer half-step handles** than the triangles.

The ninth-crossing test still gives the first distinction, with $192m$ choices against zero. In the preceding inclusion-exclusion proof, each connected component of each ordinary graph being counted can choose any one of the $m$ copies independently. All counts before nine therefore continue to agree.

## Reproduction and scope

~~~console
python -B lab/unmarked_words.py --search 10
python -B lab/unmarked_words.py --compare 8 0125 0134 --model
python -B lab/unmarked_words.py --compare 8 0123 0124
python -B lab/unmarked_words.py --grids
python -B lab/unmarked_words.py --grids --copies 2 --model
python -B lab/test_unmarked_words.py
~~~

The [generator](../../lab/unmarked_words.py) emits binary handle settings and counts births by dynamic programming over prefixes. The [five tests](../../lab/test_unmarked_words.py) compare the predicted first difference with actual handle costs for 670 equal-size pairs of markings up to rotation and reflection on rings of size 3 through 10. The search gives zero ambiguous pairs through seven, one at eight, none at nine and three at ten. Checks also cover the detailed records through five crossings on the eight-position pair, both sixteen-setting profiles through 99, both compressed tables and every ordered assignment of four distinct positions in the nine-crossing challenge. The cutoff for general gates and the all-length arguments are mathematical proofs. The controls are ideal. Hardware and user trials are open.

## What was known

[Witsenhausen](https://www.sciencedirect.com/science/article/pii/0097316586900890) studies the minimum dimension of finite metric embeddings. Here the fixed reset at the origin and the restriction to nonnegative positions matter. With signed coordinates, two positions using opposite sides of the origin can have zero overlap on a shared handle, invalidating the support argument.

The eight-position example uses the classical homometric pair in [Mandereau et al., Example 4.2](https://math-musique.pages.math.unistra.fr/biblioth%C3%A8que/2012%20-%20MANDEREAU%2C%20GHISI%2C%20AMIOT%20-%20Z-relation%20and%20homometry%20in%20Musical%20Distributions.pdf#page=9), rotating their first set back one position. [Godsil, §2](https://arxiv.org/pdf/1010.3231#page=2) studies subset walk matrices and resolvents. [Kiefer et al., §4](https://arxiv.org/pdf/1112.4644#page=7) use rational functions and cofactors for weighted automata with costs. The point here is the exact recovery of these walk moments from one travel count series subject to the odd crossing constraint, including the first price of failure.

The two larger graphs are the classical lattice and Shrikhande graphs studied by [Shrikhande](https://doi.org/10.1214/aoms/1177706207). The counting method relates to [Dell, Grohe and Rattan, Theorem 3](https://arxiv.org/pdf/1802.08876#page=5) on homomorphism counts at bounded treewidth. Compare the earlier [indistinguishable ring records](../puzzles/rings.md) in this project. Here the experiments distinguish binary handle requirements and the shortest successful crossing test. Historical priority for these puzzle statements has not been established.

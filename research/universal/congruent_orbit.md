# One simplex, moved without rotation

**Five translated copies of a single full-dimensional rational simplex suffice for undecidability of all-route price equivalence.** In this family the simplex is fixed, four of its copies are fixed and the remaining copy has a variable rational position. The comparison moves that copy by one fixed vector. Every handle has unit price. The result uses 174 handles in addition to the rail. It is a statement about ideal geometry with arbitrary rational precision.

The construction below works directly in the original handle space of the [orbit gate](../gates/orbit_gate.md). It leaves the difference between the minimum bills of the two devices exactly unchanged on every named reduced word. It also preserves the reduction for anonymous component counts at integer budgets.

## Fixed data and movable start

Use the [convex gate model](../gates/convex_words.md#model-and-test). For each reduced word, minimize the sum of successive Manhattan distances through one pose in each indicated opening, starting and ending with handles at zero. Add unit rail charges for the crossings and the two outer segments. All positions in a sufficiently large outer box are available for adjustment. Traversing in either direction is allowed.

Take $k\ge1$ letters in a probabilistic automaton with $n$ states. Write $m=k+3$ for the number of opening labels $S,A,D,X_0,\ldots,X_{k-1}$. The handle dimension is

$$
d=2(k+1)n+1+m.
$$

Fix all transition matrices, the output and the cutpoint. Use row distributions and row-stochastic matrices $M_b$. Let $\alpha=1/8$ and $K=k+4$. Take the thin opening simplices from the orbit construction before any enlargement. Denote their vertices by $v_i(0)$ and $v_i(e_j)$ for $1\le j\le n$, where $e_j$ is a unit distribution. The source $S$ has only $v_S(0)$. We use the following features of these prototypes.

* Use a fixed uniform start distribution $\pi_*$ and the lower test setting at $S$. The actual distribution $\pi$ and the higher setting, when used, translate just this point. Write $t_i$ for the translation. For $i\ne S$ take $t_i=0$. At $S$ change the $S\to A$ block by $\alpha(\pi-\pi_*)$. For the higher setting add $\alpha$ on the test coordinate and subtract $\alpha$ on the private source coordinate.
* All translated core poses are nonnegative. The private coordinate $p_i$ is positive on label $i$ and zero at every other label. Before translation the coordinate sum at pose $v_i(x)$ is $K+\|x\|_1/2$. The minimum sum on every prototype is $K$, and the maximum is at most $R=K+1/2$.
* In the block for $D\to A$ the contributing poses have entries $\alpha x_D$ and $x_A$. In each $A\to X_b$ block the entries are $\alpha x_A$ and $x_{X_b}$. In $X_b\to D$ they are $\alpha x_{X_b}M_b$ and $x_D$. All other labels have zero there.

The decision problem is whether minimum bills coincide on every reduced odd word. The [orbit proof](../gates/orbit_gate.md) handles the direction of repeated contacts and the reduction from an accepted nonempty input. We change only the geometry used to implement those bills.

## Building the common simplex

Let $P$ be the set of private coordinates, write $1_P$ for its indicator vector and use $e_{p_i}$ for the unit vector on private coordinate $p_i$. Choose $L=4K+7$ and $B=2$. For every prototype vertex form

$$
w_i(x)=v_i(x)+L(1_P-e_{p_i}).
$$

Let $q$ be the average of the $m$ points $w_i(0)$. The pivot coordinates form two groups.

* the private coordinates except $p_S$,
* all coordinates in the $D\to A$ block, all $A\to X_b$ blocks and the $X_0\to D$ block.

Form $T$ as the convex hull of all $w_i(x)$ above and one additional vertex $q+e_j$ for every nonpivot coordinate $j$. The opening at label $i$ is

$$
U_i=T+2L e_{p_i}+t_i+B\mathbf1 .
$$

All $U_i$ are translations of $T$. No coordinate permutation is required.

**Full dimension.** First project the original lifted vertices $w_i(x)$ onto the pivot coordinates. Consider an affine dependence, so its coefficients sum to zero. For each nonsource label let $b_i$ be the row vector of coefficients on its $n$ nonzero input vertices. The selected blocks give

$$
 b_A=-\alpha b_D,\qquad b_{X_b}=-\alpha b_A,\qquad
 b_D=-\alpha b_{X_0}M_0 .
$$

Consequently $b_A=-\alpha^3 b_A M_0$. A stochastic matrix contracts the row $\ell_1$ norm weakly. Since $\alpha<1$, all these vectors vanish. For each nonsource label the private pivot now gives $(v_i(0)_{p_i}-L)$ times its remaining coefficient equal to zero. This factor is strictly negative. The source coefficient also vanishes by the zero sum.

Each added vertex projects to the projection of $q$. In any affine dependence among *all* the vertices, replace each added point by $q$ and expand the average. The pivot argument forces every resulting coefficient on the original points to vanish. In the full space only a linear combination of distinct nonpivot unit vectors remains, so its coefficients also vanish. The number of original points is the pivot count plus one. Completing with the nonpivot coordinates gives $d+1$ affinely independent points.

**Clearance.** Every coordinate of every translated opening is strictly positive since $\|t_i\|_\infty\le\alpha<B$. On $U_i$ the private coordinate $p_i$ is at least $2L+B-\alpha$. On all other openings it is at most $L+R+1+B+\alpha$, strictly smaller. Thus the openings are pairwise disjoint and each has nonempty interior. One fixed outer box accommodates the entire family.

## Exact price comparison

Call the face consisting of the translated $w_i(x)$ at label $i$ its active face. On this face the new pose equals the original translated pose plus

$$
L1_P+L e_{p_i}+B\mathbf1 .
$$

At two distinct successive labels $i,j$, the old poses already have their respective private coordinates strictly above those on the other pose. Each of the two differences increases by $L$. All other coordinate differences stay unchanged. Each end of the trip adds $L(m+1)+Bd$ above its old reset cost. Thus restricting the new openings to the active faces adds exactly

$$
\boxed{2L(N+m)+2Bd}
$$

to every reduced word of length $N$, including $N=1$.

**No cheaper trip through the extra directions.** Take arbitrary visit poses in $U_i$. At each visit, temporarily replace every added vertex $q+e_j$ in its convex combination by $q$. Expand that average and let $s$ be the resulting total mass of vertices with label other than $i$. The discarded displacement has norm at most $2s$, since each unit of added-vertex weight contributes $(m-1)/m$ inactive mass.

Normalize the active part to obtain an active-face pose, using any such pose if $s=1$. Relative to this pose the flattened point differs by two terms.

1. The change from mixing the prototype vectors $v$ has norm at most $2Rs$.
2. The change from the $L$ offsets increases $p_i$ by $Ls$ and decreases the other private coordinates by nonnegative amounts totaling $Ls$.

Keep only the second change first. It leaves reset costs unchanged, since it preserves coordinate sums and the shifted poses are nonnegative. On an edge between distinct labels $i,j$ it increases the absolute differences in their two private coordinates by at least $L(s_i+s_j)$ in total. Every other private coordinate had equal values on the two active poses. Here $s_i,s_j$ refer to these particular visits.

For $N\ge2$ every visit belongs to at least one such edge. This gives an increase of at least $L\sum s$ for the entire route. Restoring the first change and the discarded displacement can save at most $2(2R+2)\sum s$, because each visit participates in two distances including resets. Since $L>4R+4$, every minimizing tuple lies on its active faces.

**Singletons.** The previous strict bound uses an edge between visits. For one visit use the coordinate sum directly. Every original lifted vertex has sum at least $K+(m-1)L$, with equality at every $w_i(0)$. The extra vertices have strictly larger sum. Thus the full opening attains its least sum on the active face as well. Other minimizers can exist. A translation contributes twice its signed coordinate sum to a singleton bill whenever the translated opening stays nonnegative. The source translations here have sum zero, so changing either the start distribution or the test setting preserves the singleton. If two translations had unequal sums, their singleton bills would already differ. A common added offset cannot conceal that difference.

## Consequences and exact checks

[Rote, MFCS 2025, Theorem 1d](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.86/LIPIcs.MFCS.2025.86.pdf#page=3) gives two fixed rational transition matrices on 28 states, with the starting distribution as input. This gives $m=5,d=174$. Theorem 1b gives six fixed matrices on seven states, yielding $m=9,d=108$. The shape $T$ does not depend on the input distribution. Switching between the two devices translates $U_S$ by the fixed vector $\alpha(e_{\rm test}-e_{p_S})$.

The overhead depends on word length and is identical in both devices. In particular any one-sided price inequality survives for every word, and repeating a successful block still produces arbitrarily large gaps. At some integer budget a strict gap of more than one adds a component on just the cheaper side for that word. All other words contribute weakly in the same direction. Counts are finite at each budget because every crossing spends at least one rail unit. This proves the analogous impossibility for equality of anonymous counts at all integer budgets.

The [constructor and three tests](../../lab/test_congruent_orbit.py) implement the template for the [orbit compiler](../../lab/orbit_gate.py). Run from the repository root.

~~~console
python -B lab/test_congruent_orbit.py
~~~

The rank checks use explicit mixtures of cyclic permutations and uniform transitions at dimensions 174 and 108. These are tests of the construction at the theorem sizes. The undecidability claim relies on Rote's theorem. A two-state example checks that the template stays fixed across different rational starting positions and test settings. A third check uses one state, one symbol, output one and cutpoint $1/2$. A separate exact linear solver optimizes over the complete translated simplices. The bills agree on $S$ and $SDS$. On $SAX_0DS$ the higher test setting reduces the bill by $1/4096$.

The construction is a mathematical result about exact coordinates and exact total variation. Clearance of the openings does not give a uniform margin for measuring small cost differences. No mechanical trial or Lean proof of the common-simplex construction is claimed.

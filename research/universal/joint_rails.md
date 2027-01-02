# Which rail prices can coexist on one mechanism?

Take four rectangular openings and two travel meters. The first meter alone permits rail prices in $[1,3]$. The second alone permits $[5,9]$. A single mechanism can realize any pair **strictly inside** this rectangle, as well as $(1,5)$ and $(3,9)$. It cannot realize $(1,9)$, $(3,5)$ or any other boundary point. The price pairs $(2,5)$ and $(2,9)$ fail too.

This is a general restriction of shared geometry. We prove it for any number of openings and meters. The effect persists with arbitrarily many sliders and independently chosen positive prices.

## Experiment and result

Keep the assumptions of the [scalar inverse problem](rail_range.md#the-inverse-problem). A trial names an odd reduced crossing word and measures its **vector** of minimum travel bills. Interval projection attains the minima simultaneously. Every meter observes the same box openings and charges every slider a strictly positive unit price. We want the set of rail price vectors compatible with the full table of trials. We may change the entire geometry. Either allow point intervals throughout or require strictly positive widths throughout.

Independently compute the feasible interval for each meter, writing its endpoints as $l_j,u_j$. If any interval is empty there is no fit.

**Theorem.** The joint price set has exactly one of the following forms.

* Empty.
* A single point, with all scalar intervals singletons.
* The whole product of open intervals $\prod_j(l_j,u_j)$, with an arbitrary subset of the two corners $l,u$ added. Here every $l_j<u_j$.

There is a finite decision test. If some intervals are singletons and some have positive length, reject. If all are singletons check their one common candidate. Otherwise check the vector of midpoints, rejecting on failure. Then test each of the two corners separately, skipping those excluded by any scalar interval. Each test just compares the largest attainable supports from the scalar inversions at that vector.

## Why the supports must agree

Let the support of a nonnegative coefficient vector be the set of indices with positive weight. In any one linear system $A x=b$, $x\ge0$, the union of all possible supports can be attained by averaging finitely many solutions, one witnessing each possible index. Call it the maximal support. The matrix $A$ lists the same threshold generators for every meter.

Suppose systems with right sides $b_j$ have solutions $x_j$ with identical support. If $y$ is any other solution for meter $i$, then

$$
x_j+\varepsilon(y-x_i)
$$

is a solution for meter $j$ for small enough positive $\varepsilon$. Only entries in the common support can decrease, and there every $x_j$ is positive. Thus every attainable index for meter $i$ is attainable for every meter. Conversely, if the maximal supports agree then choosing an average for each meter gives identical supports.

This argument applies at every round of [elimination for positive widths](rail_range.md#all-compatible-rail-prices). If a common geometry exists, its nonempty-free bands survive in every system. The initial generators coincide. The maximal supports must therefore agree before the reachability test, and identical tests remove identical nodes. Induction gives identical supports and identical allowed empty-free generators at termination. The case with pins needs no reachability pruning. At any candidate vector of rail prices, apply the same argument to the empty-free block. Together these prove the necessity of the maximal support test, including when separate fits admit many distinct decompositions.

**One common mechanism suffices.** Conversely take the same maximal support at every meter, with a strictly positive vector $\lambda_s$ of weights at each supported node $s$. Use the [legal threshold paths](positive_width.md#which-patterns-can-occur-on-a-slider) or individual bands with pins. For $m$ meters choose $\varepsilon>0$ smaller than every ratio $\lambda_{s,i}/\sum_j\lambda_{s,j}$. Set

$$
a_{s,i}=\lambda_{s,i}-\frac{\varepsilon}{1+m\varepsilon}\sum_j\lambda_{s,j}>0,\qquad
\lambda_s=\sum_i a_{s,i}(e_i+\varepsilon\mathbf1).
$$

Build one copy of the scalar construction per $i$ with weights $a_{s,i}$. Price its sliders by $e_i+\varepsilon\mathbf1$. Concatenate the banks into one product of intervals for each label. Strict separation survives, positive widths survive when required, and every meter now gets its prescribed coefficients. This uses the [positive price decomposition](../travel/return_prior.md#a-minimum-handle-theorem).

## Why only two corners can survive

After the preliminary elimination, the empty-free equation has common matrix $A$ and the form

$$
A x_j=b_j-P_j d,\qquad x_j\ge0,\qquad d=2J+I
$$

with symmetric matrices written as vectors. Suppose $P$ is a joint solution with common coefficient support. Let $y$ solve the scalar equation on meter $i$ at another allowed price $P_i+\Delta$. Replacing $x_j$ by $x_j+\varepsilon(y-x_i)$ shifts its price by $\varepsilon\Delta$. The nonnegativity proof is the same. All extra inequalities, including separation, are strict at $P_j$ and remain true for a sufficiently small shift.

Consequently if one price can increase, every price can increase. If one can decrease, every price can decrease. This excludes every mixture of endpoints with interiors, opposite endpoints and mixtures of forced and variable prices.

There is one additional implication. Applying a common small shift to all meters as above produces common support equal to the union of the original support with that of $y$. Hence a joint solution at a corner of a nondegenerate product gives an interior joint solution.

Finally on a single meter the maximal support is constant throughout the open interval. Given distinct interior prices $p,q$, choose a third admissible price beyond $q$ in the direction from $p$ to $q$. A strict convex mixture of any solution at $p$ and a solution at the third price gives a solution at $q$ retaining every positive entry at $p$. Interchange $p,q$ to conclude. Thus any one interior joint solution implies the whole open product and justifies the midpoint test.

## An example with both corners

Use the [four-opening construction](rail_range.md#four-openings-program-both-endpoints) once with $(L,U,V)=(1,3,4)$ and once with $(5,9,10)$. The nonempty-free supports are identical. At interior prices all six empty-free weights are strictly positive. The lower endpoints lose just the $bcd$ band. The upper endpoints lose just the common band. These are the same losses on both meters, so both corners work. Every other boundary point fails. With two openings and pins, only the [upper corner](rail_pairs.md#several-meters-on-the-same-device) can be added since the lower endpoint is zero.

The [constructor](../../lab/joint_rails.py) takes a callable returning one vector per word and queries each probe only once. For any accepted price tuple, its method `realize` returns common boxes and a separate vector of handle prices for each meter. Use exact integers or fractions.

~~~console
python -B lab/test_joint_rails.py
~~~

The [tests](../../lab/test_joint_rails.py) exercise the two corners, an unavailable joint maximum, a singleton, incompatible readings and five three-meter layouts. They replay bills on reconstructed boxes using an independent endpoint search.

## Prior results and limits

[Mehdiloozad, Tone, Askarpour and Ahmadi](https://arxiv.org/pdf/1503.09014#page=15) study maximal positive support and relative interior in polyhedra. [Greedy algorithms for simultaneous sparse recovery](https://pmc.ncbi.nlm.nih.gov/articles/PMC4784713/) study shared support under a sparsity objective. The argument here uses maximal support for a feasibility question, with an additional order constraint on the physical bands and a common direction of variation in each meter. Historical priority for this application has not been established.

The [Lean verification](rail_pairs.md#what-lean-checks) covers the two-label band theorem with pins. The proof above for arbitrary labels and the geometry construction are mathematical arguments. The code uses exact rational arithmetic. No hardware trials are claimed.

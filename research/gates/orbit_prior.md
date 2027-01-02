# Which equivalence problem does a sliding gate encode?

For each named reduced crossing word, charge the least total distance traveled by the rail and all sliders, including return of the sliders to zero. The question concerns equality for **all** odd reduced words of two explicit devices. A single word and an upper travel bound make a different experiment. Below is a comparison with prior results and a smaller construction using a signed internal state.

## What prior results supply

* **One fixed route.** [Polishchuk and Mitchell, §2.2](https://www.cccg.ca/proceedings/2005/78.pdf#page=2) introduce the coordinate variables for Manhattan touring. With rational polytopes this gives a rational linear program for each prescribed list. [Bubeck et al., §1](https://arxiv.org/pdf/1811.00887#page=1) compare online convex body chasing to an optimum that can see the whole list. Our observer gets the offline optimum. The number of visits has no fixed bound.
* **Equality over an ordinary field.** [Kiefer et al., Proposition 3.1](https://lmcs.episciences.org/908/pdf) give a finite witness bound for the zeroness of a rational linear representation. Taking a difference tests equality of two such series. Crossing a **strict threshold** is the essential extra operation in the reduction. Equality of two unthresholded probability functions would be decidable.
* **Tropical weights.** [Krob (1994)](https://doi.org/10.1142/S0218196794000063) proved undecidability of equality over the tropical semiring. [Daviaud, Guillon and Merlet](https://drops.dagstuhl.de/storage/00lipics/lipics-vol083-mfcs2017/LIPIcs.MFCS.2017.19/LIPIcs.MFCS.2017.19.pdf#page=2) discuss the equivalent maximum convention under sign reversal. These automata can choose among different runs for a word. Their undecidability theorem alone gives no construction with symmetric metric travel, convex openings and all reverse traversals legal.
* **Iterated maps.** [Koiran, Cosnard and Garzon](https://doi.org/10.1016/0304-3975(94)90229-1) exhibit universal computation in low-dimensional piecewise-linear dynamics. In the gate the player may choose any allowed point on every visit. The required update must follow from travel minimization, including on words that ignore the intended order.

The bridge to anonymous observations uses [the convex passage theorem](convex_words.md#reduction-to-the-convex-table). At a fixed budget, positive rail cost leaves only finitely many words to consider, each contributing one component if affordable. If every price change has the same sign, a single strict change creates an unmatched component at the lower of those two prices. This inference fails in general when gains can cancel losses, as [unmarked examples](unmarked_words.md#forgetting-names-at-all-budgets) illustrate.

## Which fixed automata can be used?

[Rote, MFCS 2025, Table 1 and Theorems 1–2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.86/LIPIcs.MFCS.2025.86.pdf#page=3) gives undecidability of deciding whether some input string has acceptance probability strictly above a cutpoint. For the direct [gate construction](orbit_gate.md) and [compiler](../../lab/orbit_gate.py), $k$ input symbols and $n$ states give $k+3$ openings and $2(k+1)n+k+4$ sliders. The rail is additional.

| Source | Fixed matrices | Variable input | Openings | Sliders |
|---|---:|---|---:|---:|
| Theorem 1(d) | two of size 28 | start distribution | 5 | 174 |
| Theorem 1(b) | six of size 7 | start distribution | 9 | 108 |
| Theorem 2(b) | five of size 6 | output vector | 8 | 81 |

The abstract gives five symbols for the seven-state case. Theorem 1(b), Table 1 and the actual list in §2.10 use **six**. The two fixed matrices in §3.4 use the same seven-pair starting problem. Theorem 1(c) gives two size-18 matrices when the matrices themselves are input. That distinction matters if all shapes are required to stay fixed. Theorem 2(b) uses a fractional output and puts the changing data at the readout in the direct compiler. Its proof uses the [nonempty-pair repair in Appendix B](https://arxiv.org/pdf/2412.05198#page=22). For any convention admitting the empty input string, check its output separately. Deciding the question for nonempty strings would decide the original problem as well.

## Five openings and 114 sliders with fixed shapes

The following variation of the gate construction combines Theorem 2(b) with a binary decoder. It retains **five fixed simplex shapes**, each used once. Only the position of the source opening depends on the input, and the comparison shifts that opening by a fixed translation. This section gives a mathematical construction separate from the direct compiler.

Write the five fixed row-stochastic matrices as $M_0,\ldots,M_4$, the fixed initial probability row as $\pi$ and the variable output column as $f$. Fix the rational cutpoint $\lambda=1/6$. Put $s=f-\lambda\mathbf1$. We ask whether some nonempty product has $\pi M_{i_1}\cdots M_{i_m}s>0$.

Use labels $S,A,X_0,X_1,D$. Store a signed vector $x$ on each visit other than $S$. Its allowed region in dimension $d$ is the simplex $x_j\ge-1$, $\sum_j(1+x_j)\le 2d$. Use $d=6$ at $X_0$ and $d=24$ elsewhere. Group a long vector into four columns $x_0,x_1,x_2,x_3$ of length six.

An arrow has an exclusive block of handles. Its head displays $\mathbf1+x$ on the indicated coordinates, its tail displays $\mathbf1+\alpha F$, with $\alpha=1/256$, and all other labels display zero. Only the first arrow uses a partial input at its head. Arrows describe shared coordinates. They impose no restrictions on which opening follows which.

| Arrow | Size | $F$ at the tail |
|---|---:|---|
| $S\to A$ | 6 | $s$, against the first six coordinates at $A$ |
| $D\to A$ | 24 | $x$ |
| $A\to X_0$ | 6 | $x_0$ |
| $A\to X_1$ | 24 | $x$ |
| $X_0\to D$ | 24 | $(M_0x,M_1x,M_2x,M_3x)$ |
| $X_1\to D$ | 24 | $(x_1,x_2,x_3,M_4x_0)$ |

One test coordinate shows $1+\alpha\pi x_0$ at $D$, either $1$ or $1+48\alpha$ at $S$, and zero elsewhere. Add one private coordinate per label, zero elsewhere, to make the total coordinate sum $256+\sum_j(1+x_j)/2$ or $256$ at $S$. There are $108+1+5=114$ sliders. Every private coordinate exceeds one. Indeed a label has at most two receiving blocks each costing at most 48 in coordinate sum, at most two emitting blocks each below 30, and a test coordinate below two. The full receiving blocks make the affine maps injective.

### Why optimal visits copy the signal

Half the slider bill is the sum of the coordinate sums minus the sum of coordinatewise minima on consecutive visits. A variable visit with one incoming neighbor sees a target $v$ equal to its displayed payload, padded by zeros on missing coordinates. With no incoming neighbor take $v=0$. These targets are feasible because $-1\le F_j\le47$. Write $y=\mathbf1+x$. The part depending on its own charge and its incoming match exceeds its value at $v$ by
$$
 \tfrac12\sum_j y_j-\sum_j\min(y_j,v_j)+\tfrac12\sum_j v_j
 =\tfrac12\lVert y-v\rVert_1.
$$
Each of the other interactions is at most $24\alpha$-Lipschitz in $y$ since every linear output map has column sums at most 24. Even two cannot overcome this penalty. Thus $y=v$ at every optimum. A visit with two incoming neighbors is a sink, with no outgoing edge and no test contact. Tracing a $D$ beside $S$ backward therefore encounters only forced copies until reaching a source or a visit without input. Without input the vector starts at $-\mathbf1$ and all subsequent linear maps preserve nonpositivity.

From $S$ the first $A$ holds $(\alpha s,-\mathbf1,-\mathbf1,-\mathbf1)$. Each binary letter passes through $X_b$ to $D$ and, if needed, back to $A$. Ignore the positive common factors. Read these bits **backwards** from the test contact. Starting in block 0, a one advances the block. A zero in block $i$ emits $M_i$ and returns to block 0. A fourth consecutive one emits $M_4$ and also returns to block 0. These rules follow directly from the last two rows of the table. Thus the codes are $0,10,110,1110,1111$. An unfinished code ends at a negative block. A complete code gives a positive multiple of the required product applied to $s$. Every nonempty product occurs by reversing its encoding, starting at $S$, visiting $A,X_b,D$ for each bit and ending at $S$. Append $A$ when parity requires it.

The only change in the objective is the test minimum at each $D,S$ contact. It increases strictly exactly for a positive output, decreasing the travel price. Its value is forced in both devices, so malformed paths cannot create a false acceptance. Repeated copies of a successful block sharing their boundary $S$ accumulate the same strict saving.

The first $A$ receives the initial six entries only. Every later transfer multiplies the entire selected row by $\alpha$. For $r$ binary letters, the first block at the last $D$ is therefore exactly
$$
 \alpha^{3r-1}M_{i_1}\cdots M_{i_m}v,
$$
where $v=\alpha s$ when the decoder finishes in block 0 and $v=-\mathbf1$ otherwise. The following symbolic check compares forward block substitution with backward decoding on all 2,046 nonempty bit strings through length ten. It keeps the matrix indices and the selected initial block, so it needs no numerical matrices.

~~~python
from itertools import product

for n in range(1, 11):
    for bits in product((0, 1), repeat=n):
        # Each entry is (matrix indices in order, initial block number).
        y = [((), i) for i in range(4)]
        for bit in bits:
            w, j = y[0]
            moves = [((i,) + w, j) for i in range(5)]
            y = y[1:] + [moves[4]] if bit else moves[:4]
        word, j = (), 0
        for bit in reversed(bits):
            if bit and j < 3:
                j += 1
            else:
                word += (4 if bit else j,)
                j = 0
        assert y[0] == (word, j)
~~~

### Filling the openings

At each label take an anchor vertex of its image simplex. For each coordinate $j$ outside one full receiving block add the anchor plus $e_{\rm private}+e_j/4$. At $S$ use all coordinates. These directions are independent on the remaining coordinates since the private coordinate itself is among them. This gives full-dimensional disjoint rational simplexes in the same space. On projecting a mixture back to the original face, let $t$ be the total weight of the extra vertices. The private displacement $t$ adds to both incident distances, since adjacent labels differ and the other original private value there is zero. The remaining perturbation has norm at most $t/4$ per incidence. Thus only original faces can minimize, including at the reset ends. A sufficiently large outer box permits free adjustments.

### The same shape can be used five times

Instead of filling each face separately, apply the [common-simplex construction](../universal/congruent_orbit.md#building-the-common-simplex) to these five thin faces. The anchors here have $x=-\mathbf1$ and common coordinate sum $K=256$. The maximum sum is at most $R=280$. Use $f=\lambda\mathbf1$ and the lower test position for the prototype source. Restoring $f$ translates only the source point, changing its outgoing coordinates and compensating on its private coordinate. Both source translations have zero coordinate sum and infinity norm below one.

Here is the rank check needed for the different block sizes. Use all private coordinates except that of $S$ as pivots together with the blocks $D\to A$, $A\to X_0$, $A\to X_1$, $X_0\to D$. The latter blocks have $24+6+24+24=78$ coordinates. On the tangent directions within the four variable faces, the linear map to those blocks is invertible. Indeed in its kernel the perturbations satisfy
$$
 u_A=-\alpha u_D,\qquad u_{X_0}=-\alpha(u_A)_0,\qquad
 u_{X_1}=-\alpha u_A,\qquad u_D=-\alpha(M_i u_{X_0})_{i=0}^3 .
$$
Taking infinity norms around the first cycle forces zero because the matrices are row-stochastic and $\alpha^3<1$.

For the remaining four columns take the lifted anchor of each nonsource face minus the lifted source anchor. In the four private rows this contributes $-L I$ plus a constant matrix. The tangent columns are independent of $L$, as are all nonprivate entries. Thus the projected determinant is a degree-four polynomial in $L$ with nonzero leading coefficient. Choose any integer $L>4R+4$ with nonzero determinant, which requires testing at most five consecutive integers. The [completion and cost argument](../universal/congruent_orbit.md#exact-price-comparison) now applies with $B=2$. Every bill gains the same amount in both devices for any given length. In particular the result for five openings and 114 sliders permits five translated copies of **one fixed full-dimensional rational simplex**.

This is an upper bound on the dimension needed by this reduction. The arguments assume exact arithmetic and unbounded route lengths. The smaller variant has no Lean verification or hardware trials. No assertion of historical priority or minimal dimension is made.

## Construct and check the 114-slider geometry

The [signed decoder](../../lab/signed_orbit.py) accepts five rational stochastic matrices with up to six states, a starting distribution and a variable output vector. It constructs the common simplex, searches the five candidate lifting heights, and provides one translation per opening plus a second position for the source. A test fixture uses cyclic permutations mixed equally with the uniform transition matrix. This fixture exercises the geometry at the claimed dimension. The undecidability argument uses the fixed matrices in the cited source theorem.

~~~console
python -B lab/signed_orbit.py 0
python -B lab/signed_orbit.py 4
python -B lab/test_signed_orbit.py
~~~

Symbol 0 takes five crossings. The first minimum is 25485 and the saving from moving S is exactly 5/25769803776. Symbol 4 produces a tie. Add `--geometry` to emit all 115 vertices and the translations as rational data. The outer box may extend from zero to four times the selected lifting height on each axis.

The [checks](../../lab/test_signed_orbit.py) compute affine rank independently, hold the template fixed across two different output vectors, compare the signed state to direct stochastic evolution on all 155 nonempty strings through three symbols and reconstruct selected optimal trips from barycentric coordinates of the exported vertices. They include reversed records, an incomplete code and a contact with two incoming neighbors. For that contact the coordinatewise maximum of the two incoming displayed vectors minimizes the local charge. This is feasible because each entry lies between zero and $1+47/256$ after padding and the total is therefore below twice the local dimension. The tests verify individual witnesses. The proof supplies the global optimum argument.

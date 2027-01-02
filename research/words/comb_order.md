# The best gap order for a translated comb

**With eight contacts and five presses, identify one concealed setting among 756.** Use contact offsets $0,1,2,6,20,34,96,316$. No rigid spacing handles 757. The same rule below solves every contact count and press count without a span cap. It also finds the least span for the maximum capacity.

Use the [concealed step](../travel/adaptive_reader.md#a-concealed-step-and-a-movable-comb) model. A stop at integer $x$ raises exactly those contacts at addresses at most $x$. Translate the comb by any integer before pressing. The answer is the whole bit string, the motion is free, and later presses can depend on all earlier replies. Start with consecutive candidate settings. Presses leave the stop fixed. We optimize identification in **one** chamber. For the two-chamber equality test the second chamber then needs just one press with the displayed comb, since it has a unit gap.

## An integer recipe

Take $T\ge1$ presses and $G+1$ contacts. With $G=0$ the answer is $2^T$ by binary search. For $G>0$ divide

$$
3T+G-1= T d + h,\qquad 0\le h<T .
$$

1. For positions $i=0,\ldots,T-1$, set $d_i=d+\lfloor(i+1)(h+1)/T\rfloor-\lfloor i(h+1)/T\rfloor$. **Reduce the last entry by one.**
2. Try that list and its reversal. For each list set $a_0=d_0-2$ and $a_i=d_i-3$ for $i>0$. Reverse the digits before subtracting, since the initial subtraction differs.
3. Start with capacity $c_0=1$ and span $s_{-1}=0$. At step $i$, install $a_i$ gaps of length $c_i$, giving
   $$
   s_i=s_{i-1}+a_i c_i,\qquad c_{i+1}=2c_i+s_i.
   $$
   The two lists give the same maximum $c_T$. Keep one with smaller span.

The two lists, possibly identical, exhaust the optimal **batch counts**. For the example above, the digits are $4,4,5,4,4$, giving batches $2,1,2,1,1$ and capacities $1,4,14,62,220,756$. At the first press place the leftmost contact 220 addresses above the lowest candidate. The two outside answer intervals have size 220, and the intervening intervals have the gap sizes. Recurse in the indicated interval using the available earlier gaps.

The [batch reduction](../travel/adaptive_reader.md#designing-the-gaps-under-a-span-limit) gives the recurrence and reduces the problem to optimizing nonnegative integer counts totaling at most $G$. An additional gap strictly helps in the uncapped recurrence, so all $G$ are used. For any physical optimizer sort its gaps and assign each to its first usable batch. The batch upper bound can lose no capacity at any step, since a strict loss propagates by doubling. Each gap therefore has its full assigned length and no gap is unused. This proves the span assertion once the list of maximizing counts is known.

## Every optimal spacing

On the **unsorted** comb the [exact run formula](../travel/adaptive_reader.md#exact-capacity-of-any-rigid-comb) uses the largest sum in a consecutive run of usable gaps. To attain every batch upper bound, all usable gaps must therefore be contiguous at every step. This condition also suffices. Start with the $a_0$ unit gaps, nonempty when $G>0$. Split each later batch freely between the two ends. Every split is recoverable by deleting longer gaps first.

For a maximizing batch word $a$ this gives $\prod_{i=1}^{T-1}(a_i+1)$ distinct arrays of gaps in left-to-right order. Sum over **distinct** maximizing words. Different words cannot give the same gap multiset, since before their first disagreement the next gap length agrees, but its multiplicity then differs. To count mod reflection, add one for each word with every $a_i$ even for $i>0$, then halve the total. Those are exactly the words admitting a symmetric split, one each. The example has **24** optimal arrays or **12** up to reflection. All have span 316.

## Why only two digits survive

Eliminating $s$ gives $c_1=2+a_0$ and $c_{i+1}=(3+a_i)c_i-2c_{i-1}$ for $i>0$. Thus $c_T$ is the determinant of a symmetric tridiagonal matrix with diagonal $d_0,\ldots,d_{T-1}$ and off-diagonals $\sqrt2$. Its leading minors are positive. The first entry must be at least two and the others at least three.

Suppose the largest entry $B$ and smallest $A$ differ by at least two. Choose a nearest such pair. Move one unit from $B$ to $A$, a legal allocation. To see the strict improvement, eliminate all positions except these two by a Schur complement. The remaining two diagonals are $A-u,B-v$. The eliminated principal determinant is positive and the effective off-diagonal does not change. The gain in the two-by-two determinant is

$$ B-A-1+u-v. $$

Each neighbor side in an eliminated interval contributes a shift obtained by starting from zero at the far end and iterating $z\mapsto2/(d_i-z)$ toward the retained site. Every contribution lies in $[0,1)$ unless a chain includes the possible initial two. In that case the first step gives one and all subsequent steps give at most one. Thus $v<2$, proving positivity for $B-A\ge3$.

If $B-A=2$, every digit between the chosen sites equals $A+1$ by nearest choice. Their inward contributions are identical. The outer contribution to $v$ is strictly less than one, since a two, if present, is the retained minimum. This again gives strict improvement. At a maximum the digits therefore differ by at most one. Their prescribed sum forces $T-h$ copies of $d$ and $h$ of $d+1$. As $G>0$, now $d\ge3$, so all permutations are feasible.

## The known word theorem and its application here

[Ramharter](https://emis.de/ft/19321) studied maximization of binary singular continuants. [De Luca, Edson and Zamboni, Theorems 3 and 3.21](https://arxiv.org/pdf/2105.00496#page=5) characterize the relevant binary words and establish uniqueness up to reversal within each class of fixed letter counts. Their ordinary semi-regular determinant uses off-diagonals one. We need to verify the same combinatorial condition for off-diagonals $\sqrt2$.

Write $K(v)$ for our determinant on a word, $K(\varnothing)=1$, and $\bar v$ for reversal. Let $F(v)$ equal twice the determinant with the first letter deleted divided by $K(v)$, with $F(\varnothing)=0$. Then

$$
 F(av)=2/(a-F(v)).
$$

All values are in $[0,1)$. Since the digits are integers, $F$ strictly reverses lexicographic order with **extensions before their proper prefixes**. Indeed a smaller first digit outweighs any tail difference, and prepending equal digits preserves the comparison.

Take a contiguous factor $v$ of length at least two in $uvw$. Eliminate the outer pieces $u,w$. They reduce the first and last diagonal entries of $v$ by $F(\bar u)$ and $F(w)$. Expand in these two corrections. On reversing the factor, the constant and mixed terms cancel by reversal symmetry. The difference is

$$
 K(uvw)-K(u\bar v w)
 =\frac{K(u)K(v)K(w)}2
   \big(F(w)-F(\bar u)\big)\big(F(v)-F(\bar v)\big).
$$

At a maximum this is nonnegative for every factor. Whenever both comparisons are strict we must have $v<\bar v$ exactly when $w<\bar u$. This is the cited **singular word condition**. The [uniqueness theorem](https://arxiv.org/pdf/2105.00496#page=18) now applies to the two digits. Reversal preserves the determinant, so the singular pair exhausts the maximizers.

For clarity, the [binary characterization](https://arxiv.org/pdf/2105.00496#page=5) gives the floor formula directly. Call the smaller letter $a$ and larger $b$. With one $a$ use $ab^{T-1}$ or its reversal. With at least two $a$'s, change the last $a$ of a word of form $aya$ to $b$. The required $ayb$ is a power of a lower Christoffel word with $h+1$ copies of $b$, so its bits are the successive differences of $\lfloor i(h+1)/T\rfloor$. Changing the last bit back gives step 1. The all-equal case also follows directly. This use of the word theorem is prior work. The determinant balancing and the factor comparison above supply the reduction for this comb.

## A finite span changes the optimizer

The previous argument cannot be applied unchanged to a clipped batch. Take two presses, three gaps and maximum span four. The unconstrained optimum has batches $(2,1)$ and capacity 14. Clipping its last gap gives capacity 12. Three unit gaps instead give 13. This is optimal since with at most two unit gaps the first capacity is at most four and the total span at most four. At least three unit gaps use the entire gap count.

**Even optimizing the prefix can lose.** For each shorter horizon and each possible number of gaps, try every uncapped maximizing prefix. Put all remaining gaps in the next batch, pad with zeroes and clip the running span. Include the empty prefix and full-horizon optima. With four presses, nine gaps and span 209 these 34 candidates handle at most 464 settings. Among all 220 allocations the unique optimum is $(3,2,3,1)$ with capacity 465. It has capacities $1,5,23,128,465$ and spans $3,13,82,209$. Its three-step prefix sacrifices two settings relative to $(3,3,2)$ but leaves eight more units of useful span already installed. That gain can pay off before the carriage is full.

One exact reformulation may help with the capped problem. For a fixed allocation let $c_j$ be its **uncapped** prefix capacities. The final capacity at span $L$ is
$$
\min_{0\le j\le T}\left(2^{T-j}(c_j+L)-L\right).
$$
Indeed each expression bounds the answer above by allowing full span after step $j$. The bound at the prefix just before the first clipping is attained, since the clipped span then stays full. With no clipping take $j=T$.

Run `python -B lab/test_comb_order.py`. The [checker and constructor](../../lab/test_comb_order.py) compare the maximizing batch sets against every allocation through nine presses and ten gaps, solve six examples by direct bit replies over all useful translations and test the published examples. These checks concern exact sensing and free translation. No physical trial or Lean verification of the reduction is claimed.

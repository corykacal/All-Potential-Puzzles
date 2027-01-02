# Four command prices beat every fixed sequence of permutation blocks

A machine with **365 states**, four positive command prices and a shortest win of **122 commands** admits more distinct shortest words than any fixed sequence of permutation blocks at that state and length budget. All wins cost exactly **610**. The excess is small in the first example and grows exponentially along a family of examples.

The prices $1,5,6,8$ are Sidon. Each unordered pair, including doubles, has its own sum. The [pair and triple theorem](word_resources.md) gives an exact optimum for those block sizes at their prescribed budgets. Does the next mix of three- and four-dimensional cubes still maximize the word count? For this scalar observation, **no**.

| All shortest wins | States | Commands | Price | Distinct words |
|---|---:|---:|---:|---:|
| 22 triples on $\{1,6,8\}$ and 14 quadruples on $\{1,5,6,8\}$ | 365 | 122 | 610 | 2768757324160515021020876199256129536 |
| Three choices of cumulative price at each internal depth | 365 | 122 | 610 | 2769224991218574735216264708917384533 |

Here a permutation block specifies one multiset. Every ordering of it is allowed. A sequence fixes the blocks and their order in advance. We will bound **all** such sequences, even with repeated letters, varying block sizes, reused alphabets and arbitrary command prices. This comparison allows any implementation, including nondeterministic ones, provided its entire shortest language is that prescribed product.

## A dial with three allowed readings per step

A state records depth and cumulative price. A command advances the depth by one and adds its price. It is legal exactly when the resulting price is present in the new layer. Reach the sole final state to win. A separate reset can take the mechanism back to its start. The model counts distinct forward command strings and imposes no geometric or tolerance conditions.

For easier arithmetic subtract one from each command price. This subtracts $j$ from every reading at depth $j$ and leaves all transitions unchanged. The adjusted prices are $0,4,5,7$. Their ten unordered pair sums are
$$
0,4,5,7,8,9,10,11,12,14.
$$
Let $k=d-4\ge0$ and use the following successive layers for length $d$.

| Depth | Allowed adjusted price |
|---|---|
| $0$ | $0$ |
| $1$ | $0,4,5$ |
| $2+i$, $0\le i\le k$ | $4+4i+\{0,1,4\}$ |
| $d-1$ | $4d-\{4,5,7\}$ |
| $d$ | $4d$ |

Add $j$ back at depth $j$ to implement the positive prices. Counting the two singletons and three states at each internal depth gives $S=3d-1$. Every listed state is used. To see this, order the middle layers by offsets $0,1,4$. Both the two-step entrance counts and the two-step exit counts in that order are $x=(2,2,1)$. Every middle transfer has incidence matrix
$$
M=\begin{pmatrix}1&1&0\\0&1&1\\1&0&1\end{pmatrix}.
$$

The diagonal adds four. The other three transitions in cyclic order add five, seven and zero. The total adjusted cost of these three moves is also the cost of three diagonal moves. A player can decide **when** to progress around this cycle. In a mechanism, three detents on a wheel and a command that leaves its position unchanged can encode this middle portion. The depth, initial and final transitions and price readout are additional requirements. This is a theoretical construction.

## Exact growth

There is one letter per allowed edge, so the number of words is
$$
K_d=xM^kx^\top=\frac{25\cdot2^k+z_k}{3},\qquad
(z_0,\ldots,z_5)=(2,1,-1,-2,-1,1),\quad z_{k+6}=z_k.
$$
Indeed $M=I+P$ for a three-cycle $P$. On the constant coordinates $M$ doubles, accounting for $(2+2+1)^2/3=25/3$ times $2^k$. On the remaining plane $I+P+P^2=0$, so $M^2=M-I$ and $M^3=-I$. The initial counts $9,17$ now give the displayed residual sequence.

Take integer $t\ge1$ and choose
$$
d=17t+3,\qquad a=3t+1,\qquad b=2t.
$$
A tower of $a$ three-cubes and $b$ four-cubes uses $3a+4b=d$ commands and $1+7a+15b=3d-1$ states. Using the letters in the table, each block averages five per command, in every ordering. These towers give
$$
T_t=6^a24^b=6\cdot124416^t.
$$

At $t=7$ the inequality $25\cdot2^{118}-2>18\cdot124416^7$ holds by integer multiplication. It persists for every larger $t$ since the leading terms increase by factors $131072$ and $124416$ respectively. Thus $K_d>T_t$ for every $t\ge7$. The ratio is asymptotic to
$$
\frac{25}{36}\left(\frac{256}{243}\right)^t.
$$
The smaller six positive parameters in this family give fewer words than the towers. No minimality over other constructions is asserted.

## No different choice of permutation blocks can catch up

Write $m_1,\ldots,m_p>0$ for the multiplicities of the different letters in one block. Define
$$
l=\sum_i m_i,\qquad
s=\prod_i(m_i+1)-1,\qquad
W=\frac{l!}{\prod_i m_i!}.
$$
The block needs $s$ states beyond its entrance and supplies $W$ words. A counter per letter realizes these numbers. For the lower bound, each possible vector of used counts occurs along a shortest word. Two different vectors at the same depth cannot share a live state, even in a nondeterministic implementation. Exchanging their continuation paths would give an accepted word of the same length with the wrong counts in that block. Different depths cannot share a live state either, since one could splice a shorter win. Summing $s$ across blocks therefore counts required states beyond the global start, allowing a shared boundary between consecutive blocks.

Put $\alpha=(2187/2)^{1/17}$ and $\beta=(32/3)^{1/17}$. We claim
$$
W\le\alpha^l\beta^{s-l},
$$
with equality exactly for three or four distinct letters each used once. The constants satisfy $\alpha>3/2$ and $\beta>8/7$ by taking seventeenth powers.

**Distinct letters.** For one and two letters the bounds are strict. At lengths three and four we get $\alpha^3\beta^4=6$ and $\alpha^4\beta^{11}=24$. Passing from $l$ distinct letters to $l+1$ multiplies the right side by $\alpha\beta^{2^l-1}$. At $l=4$ this exceeds five. With each further step the multiplier grows by $\beta^{2^l}>6/5$, at least the growth ratio of $l+1$.

**Repeated letters.** Induct on length. Remove one occurrence from a largest class of size $m\ge2$. Let $Q$ be the total size of all other classes and let $P$ be the product of one plus each of their sizes. Restoring the removed occurrence multiplies the word count by $1+Q/m$ and the allowance by $\alpha\beta^{P-1}$.

* For $Q\le1$ the word multiplier is at most $3/2$.
* For one other class of size $Q\ge2$, maximality gives $Q\le m$. When $Q\ge3$ the allowance multiplier exceeds two. At $Q=2$ and $m\ge3$ it exceeds $5/3$. The remaining block $(2,2)$ satisfies $6<\alpha^4\beta^4$ directly.
* With at least two other classes, $P\ge2Q$. For two positive sizes $a,b$, this follows from $(a-1)(b-1)\ge0$. Merging any pair of classes decreases the product, proving the bound for larger lists. At $Q=2$, $\alpha\beta^{2Q-1}>2$. Thereafter its growth ratio $\beta^2$ exceeds $5/4$, while $1+Q/2$ grows by a ratio at most $5/4$. This gives strict inequality for the restoration at every such $Q$.

Multiply the bounds over the sequence. Its word count at length $d$ with at most $S$ states is at most $\alpha^d\beta^{S-1-d}$. For our parameters this equals $T_t$. Since $\beta>1$, equality consumes all available states. Only triples and quadruples of distinct letters can occur, and solving the two budget equations fixes their numbers uniquely. Reordering blocks or changing their letters while retaining feasibility cannot improve the result.

## What remains open

The scalar price permits different letter counts. A win consisting solely of commands priced five is possible. Another win has precisely one occurrence of each of the three other commands, using the same total price. Thus this counterexample does not settle the three/four-block proposal for Boolean lattices, where every ground element is used once. See [Johnson, Leader and Russell, Conjectures 5 and 6](https://arxiv.org/pdf/1309.4643#page=3) and the [larger-dimensional counterexample, Theorem 3.4](https://arxiv.org/pdf/2604.05661#page=10). It also leaves open the optimal count among arbitrary Sidon machines at these budgets, including machines that allow only some permutations or choose among different block orders.

## Independent checks

Run [the tests](../../lab/test_sidon_words.py) with

~~~console
python -B lab/test_sidon_words.py
~~~

They reconstruct the edges from prices, check accessibility in both directions, enumerate short words, compare the recurrence through length 160 and check all four-letter cube mixes at length 122. A separate integer check of the block inequality visits all 1,667 nonempty multiset shapes fitting the first example's budgets, allowing any alphabet size. The proof of the infinite family is mathematical. There is no hardware or Lean verification of this comparison.

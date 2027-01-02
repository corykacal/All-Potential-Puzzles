# The cost of ordering an omission-resistant staircase

On a single blind staircase, the long-run price of one more skipped command
is one step per distinct direction. How hard is it to find the constant
term in that price? When the number of directions can grow, the answer
encodes the **minimum feedback arc set** of any connected Eulerian digraph.
The encoding uses one circuit and two short paths in reverse order.

## Decision problems

Let $w=w_1\ldots w_d$ be a nonempty word on $m$ distinct symbols. A
program costs its length and succeeds if every deletion of at most $k$
of its positions leaves $w$ as a subsequence. Write $L_w(k)$ for the
minimum cost. By the [staircase theorem](tilt_chain.md), for all sufficiently
large $k$ this minimum is $mk+B(w)$. We use its periodic embedding formula
for $B(w)$ below.

With an explicit word and nonnegative integer budgets, **both decisions
are NP-complete**, even if adjacent symbols of the word must differ.

* Given $w,b$, is $B(w)\le b$?
* Given $w,k,N$, is $L_w(k)\le N$?

The result holds with unary or binary numbers. It applies to the abstract
single-word problem and to a staircase with one independent positive axis
per symbol if dimension is allowed to grow. Place one chamber at each
prefix count vector. Nonconsecutive chambers have lattice distance at least
two. Each axis run has at most one edge because consecutive directions
differ. A trip from the initial chamber to the end must make the positive
moves of $w$ in order, even if it also moves backwards. A positive-only
script containing $w$ reaches the end from every hidden start. There is
no feedback before declaration and the error budget counts omissions.
The same reasoning applies to every surviving script. For a single
three-axis track the intercept instead takes linear time. These hardness
claims require an unbounded alphabet.

## Which changes of direction cost extra?

Choose a linear order $\pi$ and repeat it periodically. Match $w$ greedily
from left to right. For each letter $a$ count its slots from the first to
the last matched occurrence, inclusive, even if some slots went unused.
The staircase theorem minimizes the sum of these counts over the orders.

Let $c_j$ be the number of letters occurring on **both** sides of the cut
after position $j$. Consecutive matches advance to the next period exactly
at a weak descent of $\pi$. Each such advance costs one extra slot for each
letter spanning this cut. Every letter contributes one initial slot. Hence
$$
B(w)=m+\min_\pi \sum_{j=1}^{d-1}
     c_j [\pi(w_j)\ge\pi(w_{j+1})].
$$
In particular $d\le B(w)\le md$. Collect these weights in $W_{ab}$ by
ordered adjacent pair $ab$. Inserting $a$ last in an order of a subset $S$
charges all its arcs to members of $S$, including its loops. Thus
$$
D(\varnothing)=0,\qquad
D(S)=\min_{a\in S}\left(D(S\setminus\{a\})+\sum_{b\in S}W_{ab}\right),
\qquad B(w)=m+D(\operatorname{alph}(w)).
$$
Find all $c_j$ by updating the number of active letters at first and last
occurrences. Precompute the subset sums of each row by removing one bit.
This costs $O(d+m2^m)$ arithmetic operations on indexed symbols and
$O(m2^m)$ auxiliary entries. The analogous **unweighted** descent objective
for the number of alphabet repetitions and a subset algorithm appear in
[Qi and Yang's USACO analysis](https://usaco.org/current/data/sol_prob1_gold_jan21.html).
Here a descent can charge several letters, or none.

## One tour with mirrored ends

Take a connected loopless Eulerian digraph $G$ on $m\ge2$ vertices, with
one symbol per vertex. Minimum feedback arc set is NP-hard in this class
by [Perrot and Pham, Theorem 2](https://arxiv.org/pdf/1303.3708#page=7).
Let $\tau(G)$ be the fewest arcs whose deletion makes $G$ acyclic.
Equivalently it is the minimum number of backward arcs over all vertex
orders. Removing the backward arcs suffices, and a topological order
after any successful deletion has only deleted arcs going backwards.

List the vertices of a directed Euler circuit as $v_0,v_1,\ldots,v_q=v_0$,
where $q$ is the arc count. List all vertices other than $v_0$ in any
order $p_1,\ldots,p_{m-1}$. Form the single word
$$
w=p_1\cdots p_{m-1}\ v_0v_1\cdots v_q\ p_{m-1}\cdots p_1 .
$$
It has length $q+2m-1$ and no adjacent equal symbols. All letters span
every cut inside the tour, since even $v_0$ occurs at both ends. The tour
therefore charges $m$ per backward arc. Put $p_m=v_0$. The cut from $p_j$
to $p_{j+1}$ on the left and its reverse on the right each span exactly
$j$ letters. Exactly one of this pair is a descent in **every** order.
This makes the entire outside contribution independent of the order.
Consequently
$$
\boxed{B(w)=\frac{m(m+1)}2+m\tau(G).}
$$
For the directed triangle $X\to Y\to Z\to X$, the word $YZXYZXZY$ has
intercept $6+3=9$. The formula reduces the threshold $\tau(G)\le t$ to
the first decision with $b=m(m+1)/2+mt$. An order is a polynomial-size
certificate, proving NP-completeness.

## A finite omission budget and binary input

For clarity a coarse cutoff sufficient for the reduction is $k\ge d^6$.
Here is the bound from the constant-block argument of the
[eventual-intercept theorem](tilt_chain.md). A shortest script has length
at most $mk+B$ by the periodic construction, where $B=B(w)$. Take its
$k+1$ strictly ordered copies of $w$ indexed by $t=0,\ldots,k$. For
each pattern position $i$, subtract $t$ from the one-based occurrence
rank of the matched symbol within the script. The resulting integers
$h_i(t)$ are nondecreasing and in $[1,B]$. Indeed every letter has at
least $k+1$ copies and the final rank for any letter is at most
$mk+B-(m-1)(k+1)$.

There are at most $1+d(B-1)\le d^3$ consecutive blocks of constant vectors.
Since $mB\le d^3$, at least one block has $mB+1$ rows when $k\ge d^6$.
This suffices for the periodic lower bound. In detail, on this block each
transition $a=w_i$ to $b=w_{i+1}$ requires the slot of $a$ of rank
$t+h_i$ to precede the slot of $b$ of rank $t+h_{i+1}$. Every simple cycle
of transitions has strictly positive sum of weights $h_{i+1}-h_i$.
Otherwise chain its comparisons by adjusting $t$ to reuse each matching
rank at the next edge. Each change is at most $B$ in magnitude and there
are at most $m$ edges, so a translation keeps all rows in the block. This
would force a slot to precede a slot of its own letter of no greater rank.

Thus real phases satisfying $\lambda_a-\lambda_b<h_{i+1}-h_i$ exist.
Reverse each transition, decrease its weight by $1/(m+1)$ and use shortest
distances from a new zero-cost source. There is no negative cycle. Perturb
slightly to give distinct fractional parts. Then $\lambda_{w_i}+h_i$
strictly increase, embedding the pattern in the periodic order of the
fractions. For each letter, its inclusive span of ranks in this row is at
most its script count minus $k$, by the other ordered rows before and after
it. Greedy matching can only reduce each span, since each weak descent
within it necessarily advances a period. Summing proves the lower bound
$mk+B$ at the stated cutoff.

Now use $k=d^6$ and $N=mk+b$ to reduce the first decision to the second.
The hardness instances have polynomially bounded numerical parameters,
even with $t$ capped at $q$. For membership in NP when $k\ge d^6$, certify
the periodic order and compare its cost plus $mk$ to $N$ using integer
arithmetic. For smaller $k$, repeating each letter $k+1$ times gives a
polynomial upper bound $d(k+1)$. A certificate supplies a script of at most
this length and at most $N$, together with the $k+1$ ordered embeddings.
Checking the letters and strict inequalities in both directions suffices
by the staircase theorem. This avoids writing a script of exponential
length for a large binary budget.

## Evidence and scope

Run **python -B lab/test_chain_order.py**. The [checker](../../lab/test_chain_order.py)
compares the weighted subset recurrence with
[periodic matching](../../lab/tilt_chain.py) on all 3,279 nonempty ternary
words through length seven. It tests the reduction on all 125 connected
loopless simple Eulerian digraphs on two through four labeled vertices,
one circuit per graph. The independent feedback oracle enumerates arc
deletions and repeatedly removes sources. It uses no vertex-order scores.
The cutoff and asymptotics are mathematical arguments. These checks do
not establish historical priority, Lean verification or a physical trial.

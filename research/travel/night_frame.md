# Two shortest solutions separated by an exponential edit

Three washers suffice for an exponential jump in the [Night Line frame width](night_count.md#how-wide-a-frame-do-you-need). **With any two-washer permission table, adjacent swaps suffice.** The difference comes from which rows can share the washers. Ordinary interchangeable washers have width at most four at supply three.

Here we give a table with only two shortest solutions on $n$ rows. The exact smallest edit connecting them replaces

$$
\boxed{2^{n-4}+8\ \text{consecutive clicks}.}
$$

The two scripts have different click inventories. If a puzzle needs a single set of physical tiles, one extra row gives an exponential example with identical inventories too.

## A forty-click challenge

Use nine rows of left, center and right positions. Slide one counter one space per click. A center needs a washer and, except on row 1, a right counter directly above it. Check the [full circuit rule](../puzzles/night_three.md#which-positions-count). Read the right counters from top to bottom, marking each immediately followed by a center. Each run of marks after an unmarked right counter must have even length. The initial run is unrestricted.

Any one row may be centered. For simultaneous centers all their indices must lie in **one** of these groups.

~~~
 3 7 9     4 6 9     5 7     2 4
~~~

Start at **LLLRCRRRL**, in order from row 1 to row 9. Reach **LLLRCRRRR** in forty clicks. Can you start by moving row 5 left? Can you start by moving row 7 left? Reverse a solution to reset.

**Both work.** These are the two shortest solutions. A positive number moves that row right, a negative one moves it left.

~~~
-5 +1 +1 +2 +2 -1 -1 +3 +3 +1 +1 -2 -4 -4 +2 -1 -1 -3 -7 +9
+9 +7 +3 +1 +1 -2 +4 +4 +2 -1 -1 -3 -3 +1 +1 -2 -2 -1 -1 +5

-7 -7 +5 +1 +1 +2 +2 -1 -1 +3 +3 +1 +1 -2 -2 -1 -1 -4 -6 +9
+9 +6 +4 +1 +1 +2 +2 -1 -1 -3 -3 +1 +1 -2 -2 -1 -1 -5 +7 +7
~~~

The challenge is the differing segment of the two home solutions. Any shorter segment or a third shortest segment would, by splicing, shorten a home solution or give a third one. In this example even the first and last clicks differ, so no shorter frame connects the answers.

## Which rules force the jump?

For the home game start with every row left. Finish with only the final row right and the others left. Every click costs one in either direction. A script records signed row numbers. An edit replaces consecutive clicks by the same number of clicks, keeping a complete shortest solution. We first allow arbitrary replacement. The frame width is the least maximum edit length needed to connect all shortest solutions.

Let $p\ge3$, $n=p+6$ and $M=2^{p+1}$. Keep all singletons and exactly the subsets of these four groups, including the empty set.

| Group | Members |
|---|---|
| First triple | $p,\ p+4,\ n$ |
| Second triple | $p+1,\ p+3,\ n$ |
| First pair | $p+2,\ p+4$ |
| Second pair | $p-1,\ p+1$ |

These are hereditary permissions with at most three centers. For this board the home optimum has length $23M+34$ and exactly two scripts. They require width $2M+8$. This gives the largest possible exponential order in $n$ for any hereditary rule, since a one-washer script of length $2^{n+1}-2$ always works, and replacing a whole optimum suffices. The [exact maximum](night_gap.md) over all hereditary rules is $2^{n-3}$ from seven rows on.

### Why there are exactly two

Use the [boundary transfers](../puzzles/night_three.md#exact-transfers-for-every-hereditary-rule). On $j$ rows $X_U$ has centers $U$, their required supports and all remaining rows left. For $j\notin V$, $Y_V$ is $X_V$ with the last counter right. Write $D_j$ for the home minimum and $a_j=D_j-D_{j-1}-1$ for the row value. The shortest transfer from $X_U$ to $Y_V$ has length $D_j-a(U)-a(V)$, where $a$ sums row values. The maximizing parked sets at $j$ maximize $a(S)$ subject to permission for $S\cup\{j\}$ with $S$ in the first $j-2$ rows.

Below $n$ there is just one maximizer $S_j$ per row. It is empty except for

$$
S_{p+1}=\{p-1\},\qquad S_{p+3}=\{p+1\},\qquad S_{p+4}=\{p+2\}.
$$

Indeed the only competition between singletons is at $p+4$ and the larger index wins by strict increase. Below $n$ no triple is allowed and row 1 can never share. Thus the [tight wait rule](night_count.md#counting-tight-waits) permits no positive wait while the last center is held. Adding row 1 is forbidden, and two unequal sets of at most one other center cannot have the same highest member. The crossing and release recursions therefore give a unique shortest transfer for every boundary pair below $n$.

Applying $D_j=2(1+D_{j-1}-a(S_j))$ gives $D_j=2^{j+1}-2$ through $p$ and then the following values.

| $j$ | $p$ | $p+1$ | $p+2$ | $p+3$ | $p+4$ | $p+5$ |
|---|---:|---:|---:|---:|---:|---:|
| $D_j$ | $M-2$ | $3M/2$ | $3M+2$ | $5M+4$ | $7M+8$ | $14M+18$ |

At $n$ the two maximal parking options are $A=\{p,p+4\}$ and $B=\{p+1,p+3\}$. They tie at value $5M/2+2$. Thus $D_n=23M+34$. A shortest home script crosses $n$ twice in succession at either $A$ or $B$, with a unique prefix and its reverse on the other side.

### Locating the first and last differences

Write $F_j(U,V)$ for the unique transfer below $n$. Write a bare index for its positive click, juxtaposition for concatenation and an overbar for reversal including sign changes. Denote singleton sets by their elements inside $F$ and empty sets by 0. The no-wait formulas are

$$
F_j(U,V)=
\begin{cases}
F_{j-1}(U,S_j)\ j\,j\ \overline{F_{j-1}(V,S_j)},& j\notin U,\\
j\ \overline{F_{j-1}(V,U\setminus\{j\})},& j\in U .
\end{cases}
$$

Set $L_T=F_{p+4}(T,0)$. Since $S_{n-1}$ is empty, the two home scripts have the form

$$
P\ \overline{L_T}\ n\,n\ L_T\ \overline P,\qquad
P=F_{p+4}(0,0)\ (p+5)(p+5),\quad T\in\{A,B\}.
$$

Expand $L_A$ by release and $L_B$ by crossing. Both end with a reversed transfer on $p+3$ rows starting in its forward direction at $X_\varnothing$. These forward transfers use the same crossing of $p+3$. Removing their common prefix leaves the reversed transfers on $p+2$ rows. Expanding that last difference gives

$$
\begin{aligned}
L_A&=(p+4)\ F_{p+1}(p,0)\ (p+2)\ R,\\
L_B&=F_{p+3}(B,p+2)\ (p+4)(p+4)\ R,\\
R&=(p+2)\ \overline{F_{p+1}(p+1,0)}\ \overline{F_{p+2}(0,p+1)\ (p+3)(p+3)} .
\end{aligned}
$$

The clicks just before $R$ differ. The two parts preceding $R$ have equal length, given by the first line as $2+D_{p+1}-a_p=M+3$. Hence the differing interval has length $2(M+3)+2=2M+8$. Since only two scripts exist, every connecting sequence must change that entire interval at once.

## Using one fixed inventory of signed tiles

The two home scripts $W_A,W_B$ have different inventories of signed click tiles. To see this, give row $i$ arbitrary positive price $c_i$. All earlier maximizers and all no-wait transfers stay fixed. By the [row difference formula](../puzzles/night_three.md#every-number-of-interchangeable-washers),

$$
a_{p+1}-a_p=c_{p+1}+c_p,\qquad
a_{p+4}-a_{p+3}=c_{p+4}+c_{p+3}.
$$

Thus the bill for $W_A$ minus the bill for $W_B$ is $2(c_p+c_{p+1}-c_{p+3}-c_{p+4})$. These are the costs through the two designated crossings, even when just one wins. Comparing coefficients and using equal net displacements shows $W_A$ has one extra click **in each direction** on rows $p,p+1$, with $W_B$ having the corresponding extras on $p+3,p+4$.

Return to unit prices. Append row $n+1$ allowed to center only by itself. The four shortest scripts are

$$
W_i\ (n+1)(n+1)\ \overline{W_j},\qquad i,j\in\{A,B\}.
$$

Issue the tiles for $i=A,j=B$. The only other solution using exactly those tiles has $i=B,j=A$. The two mixed choices have equal inventories because the row differences are unchanged on reversal. The two unmixed choices have different inventories. The common prefix and suffix lengths of the mixed choices are those of the original home pair. The least permutation window is therefore

$$
2(23M+34)+2-\big((23M+34)-(2M+8)\big)=25M+44.
$$

For ten rows this means rearranging **444 consecutive tiles out of 806**. On the original nine rows no permutation connects the two different inventories, even with the whole script available.

## Why two washers cannot do this

Take any hereditary rule allowing at most two centers, including all singletons. Even at arbitrary positive row prices every crossing maximizes over the empty set and singletons, so the strict increase of row values forces a unique choice. The only possible positive tight wait is adding row 1, since two unequal singleton-or-empty sets have no common member.

Induct on boundary transfers. At a crossing, normalize both smaller transfers by adjacent swaps. At a release, if row 1 was added just before the release, exchange the two clicks. Releasing first is legal since the center setting was regular. After release the extra unmarked R's are trailing, and a lone row 1 center is allowed. This reaches exactly the same setting at the same price. Now normalize the smaller remaining transfer. This sends every optimum to the same no-wait script. Thus width two always suffices, including when only permutations are allowed. It is attained already at five rows with two interchangeable washers.

## Reproduction and prior work

Run **python -B lab/test_night_frame.py 9** to print the two forty-click strips and **python -B -m unittest lab.test_night_frame** for the [checks](../../lab/test_night_frame.py). These compare the generated scripts with shortest paths in the traced circuit on nine and ten rows, check differences through fifteen rows, test the recurrence on larger boards and check every hereditary rule of capacity at most two through six rows.

[Gajjar, Jha, Kumar and Lahiri](https://arxiv.org/pdf/2112.07499#page=7) study changes of contiguous vertices on shortest paths. The parameter here measures the required width in clicks as a function of the number of physical rows. The two shortest scripts can be joined in one edit if the frame is wide enough. This result concerns ideal click rules, with no hardware or player trials and no historical priority claim.

# The missing track

## How to detect a constraint that leaves the optimum unchanged

**Question.** Two machines make exactly the same shortest escape. One contains an extra track. Can a player expose the difference by asking both machines to make a particular longer escape?

**Result.** On two visible tracks of height six, the unique shortest height word costs 30 beats with or without the hidden track. The cheapest complete test costs 36. A family at the same height makes the extra cost of a test arbitrarily large. It can also square the number of shortest internal walks while leaving the shortest observable word unchanged.

This is a mathematical puzzle and a proposal for play. It uses [the synchronized track rules](../travel/height_bounds.md). No physical prototype or human trial is assumed.

## Two ways to play

Write a track by its turning heights between an implicit 0 and 6. Fill every gap in unit steps. Lay out two rows of numbers and put one token on the left end of each.

~~~text
A   3251      0 1 2 3 2 3 4 5 4 3 2 1 2 3 4 5 6
B   4132      0 1 2 3 4 3 2 1 2 3 2 3 4 5 6
~~~

Each beat moves both tokens one position left or right, independently, to equal numbers. Neither can stay put. The written sequence of common numbers is the **height word**. The starting zero costs nothing. Stop at the first 6.

**Solo challenge.** Find the shortest complete escape that a third token on `0 1 2 3 2 3 4 5 6` cannot follow, however cleverly it moves. The third track has turn code `32`. Showing that one attempted third-token route fails is insufficient. Rule out every possible route.

**Two-player challenge.** The keeper secretly picks an integer $m$ from 0 to 7. Their third track has the two turns `32` repeated $m$ times. Zero means a straight track. The investigator submits a complete, visibly legal word. The keeper answers only whether the third token could follow it from start to finish. Reset after each question. Charge the full length of the word for either answer. Identify $m$ with a worst-case budget of **190 beats**. The keeper can check a word by the counting rule below, without moving an extra token.

This game uses [membership queries](https://www.cs.ox.ac.uk/people/james.worrell/DFA-learning.pdf). A keeper who exposes the first jam, chooses a single hidden route or reveals a token location changes the information available to the player.

## Distinguishing a word from a route

Let $L$ be the set of visible escape words. Let $L_m$ consist of the words in $L$ that also admit the hidden track with $m$ repeats. Write $D_m$ for the least length in $L_m$ and $C_m$ for the least length in $L_m\setminus L_{m+1}$, taking the minimum of an empty set as infinity. The sets will be nested. In particular $L_0=L$.

There are three different reasons why a search comparing minimum lengths might miss a change.

* If $D_m=D_{m+1}=C_m$, some optimal words disappear and some survive.
* If $D_m=D_{m+1}<C_m<\infty$, all optimal words survive. The constraint changes only longer escapes.
* If $C_m=\infty$, these machines agree on the entire observed language. Their internal routes may still differ.

These are logical distinctions. The finite survey below found no tie of the first kind in its restricted catalogue. A [track homomorphism](../travel/height_bounds.md) can certify that no word disappears. Equality of distances alone cannot.

## Counting rule for a hidden track

More generally use heights $0,\ldots,H$, choose $1\le k\le H-2$, and let the hidden turns be $(k+1,k)$ repeated $m$ times. The two boundary heights are $k-1$ and $k+2$. Split the visible word at visits to either boundary. Consider each passage between successive boundary visits **on opposite sides**. It has the form

$$
(k-1),\ k,\ k+1,\ k,\ k+1,\ \ldots,\ k+2
$$

or its descending counterpart. Write its length in beats as $2r+3$. There is at least one such passage on every escape. Define $b(w)$ as the minimum of these $r$ values.

**Threshold theorem.** A visible word $w$ is accepted by exactly those hidden tracks with $m\le b(w)$.

Each boundary has just one index on the hidden track. The two indices are $2m+3$ steps apart, proving necessity. For sufficiency, march between those indices and spend any extra pairs of beats retracing the middle edge. For a passage returning to its own side, bounce between the nearest middle positions as long as necessary and retrace the entry edge. Outside the middle, the hidden track follows the height directly. All these choices agree at their endpoints, so they concatenate.

For `32` this says **avoid consecutive digits `1234` and `4321`**. A tempting but incorrect test always advances the hidden token whenever it can. On `0123212323456` that strategy gets stranded trying to reach the first returning 1. The token could instead have backed up from the first 3. This short example tests the hidden rule in isolation.

## Computing the test price without enumerating words

Build the reachable, equal-height index graph of the visible tracks. Keep the vertices at all heights except $k$ and $k+1$. Between kept vertices retain the shortest positive-length paths whose interiors use only removed heights, including direct edges. Omit excursions returning to the same vertex. They cannot witness an opposite-side passage and can only increase cost.

On a retained link between opposite boundaries, let $\ell$ be its original minimum cost. Replace this by

$$
\ell_m=\max(\ell,2m+3).
$$

All other link costs stay fixed. Mark the opposite-boundary link if $\ell\le 2m+3$. A mark means the player can cross in *exactly* $2m+3$ beats.

**Proof.** Any longer duration of the same parity can be realized by walking back and forth on one visible edge strictly inside the passage. The threshold theorem tests only the resulting duration. Conversely every complete visible route splits into these links, and every admissible traverse costs at least the replacement weight. The lift of a chosen link starts and ends at the stated visible tuples, and the hidden boundary index is unique. Thus minimizing separately on each link is safe.

Let $d_s$ be distances from start and $d_t$ distances to finish in the modified graph, with the finish absorbing. Then

$$
D_m=d_s(t),\qquad
C_m=\min_{u\to v\ \mathrm{marked}}\bigl(d_s(u)+2m+3+d_t(v)\bigr).
$$

An exact separator needs one passage at the threshold and all others at or above it. Concatenating the two shortest paths through the marked link realizes this condition. The walk can repeat a vertex. Forbidding repeated vertices would erase the solution of the solo challenge.

**Consequence for large $m$.** Once $2m+3$ exceeds all finite opposite-boundary link minima, every crossing is marked. Then $C_m=D_m$. Every simple path has a cost affine in $m$ with slope twice its number of opposite-side crossings. The minimum of finitely many such functions eventually follows the smallest slope, with ties broken by the smallest constant. Thus the late behavior follows from the visible graph alone.

## A family with an arbitrarily expensive diagnostic detour

Keep $A=3251$, set $B_n=4(23)^n132$ for $n\ge0$, and use $k=2$. Parentheses here repeat **turn digits**. Thus $B_0=4132$, and $B_1=423132$. Let $z=2n+7$ and $q=2n+3$. Use zero-based indices.

The entire reduced graph has this main path. Each row gives its vertex and cost to the next row before applying the threshold.

| Vertex | Visible indices | Height | Cost to next |
|---|---|---:|---:|
| S | $(0,0)$ | 0 | 1 |
| a | $(1,1)$ | 1 | 5 |
| b | $(6,4)$ | 4 | $\max(5,q)$ |
| c | $(1,z)$ | 1 | 5 |
| d | $(6,z+5)$ | 4 | 1 |
| e | $(7,z+6)$ | 5 | 1 |
| f | $(8,z+5)$ | 4 | 5 |
| g | $(11,z)$ | 1 | 5 |
| h | $(14,z+5)$ | 4 | 1 |
| i | $(15,z+6)$ | 5 | 1 |
| T | $(16,z+7)$ | 6 | — |

One diamond attaches at g. There are two routes from g to $(11,1)$, one via $(8,4)$ and one via $(14,4)$. Each costs $q$ to the intermediate vertex and 3 from there. Edges can be reversed before the finish.

**Completeness by inspection.** On A the local passages across the middle join the index pairs $(1,6),(8,11),(11,14)$ with lengths $5,3,3$. On $B_n$ the corresponding pairs are $(1,4),(4,z),(z,z+5)$ with lengths $3,q,5$. Pair the local passages with matching height endpoints. Each pair costs the larger of its lengths because the shorter one can bounce inside. These nine combinations give five main crossings and four diamond crossings. A same-side passage through the middle returns to its own local index in both rows. Outside the middle, simultaneous unit steps give only the five displayed cost-one links. This accounts for all 14 kept vertices and 14 reversible links before making T absorbing.

Let $p=2m+3$. The only simple path from S to T gives

$$
D_m=5+4\max(5,p)+\max(5,q,p).
$$

For $m\ge1$ the path already contains a marked crossing and $C_m=D_m$. For the hidden `32` comparison,

$$
D_0=D_1=25+\max(5,q),\qquad
C_0-D_0=
\begin{cases}
6 & n=0,\\
4n+12 & n\ge1.
\end{cases}
$$

For $n=0$ the nearest diamond edge already costs 3. Go out and immediately back. For $n\ge1$ one must reach the far corner of the diamond and come back, costing $2(q+3)$. All five main crossings are too long to distinguish the machines. Thus an observer can be forced to pay arbitrarily many extra beats for a distinguishing word at **fixed height six**. The ratio $C_0/D_0$ tends to three in this family.

### Exact cost for arbitrary band widths

Give each band $j$ from level $j$ to $j+1$ a positive integer width $w_j$, the same on all tracks. Relabel every old level $j$ by the station height $h_j=\sum_{i<j}w_i$ and interpolate in unit steps. A player may reverse **anywhere**, including partway through a band. Keep the convention of stopping at the first $h_6$. This is the family in the [stretch experiment](../background/stretch.md#a-falsifiable-extension).

Write

$$
P_r=w_1+(2r+1)w_2+w_3,\qquad E=w_0+3w_4+w_5.
$$

**Theorem.** For all $n,m\ge0$ the minimum escape cost is

$$
D_m=E+4P_{\max(1,m)}+P_{\max(1,n,m)}.
$$

For $m\ge1$ the minimum test costs $C_m=D_m$. For the first hidden turn pair, $D_0=D_1$ and

$$
C_0-D_0=
\begin{cases}
2(w_1+w_2+1) & n=0,\\
2(P_n+w_3+w_2+1) & n\ge1.
\end{cases}
$$

In particular at uniform width $k$ the test costs $34k+2$ when $n=0$ and **$(6n+38)k+2$** when $n\ge1$. The extra two beats pay for a one-unit excursion. With a width-one band this excursion reaches the next station.

**1. The hidden test counts complete traversals.** Put $x=h_2$ and $y=h_3$. Split a word at visits to $x-1$ and $y+1$, each of which has a unique index on the hidden track. For each consecutive pair of visits on opposite sides, count the complete traversals between $x$ and $y$. Equivalently, retain only visits to $x,y$ during that passage, collapse consecutive equal entries and count the changes. The count is odd. The hidden track with $m$ repeats accepts exactly when every such count is at least $2m+1$.

Indeed its intervening path requires $2m+1$ complete traversals. Given enough traversals, use the first $2m+1$ to follow that path and spend any remaining pairs retracing its last middle band. Reverse this construction for a downward passage. Partial trips from $x$ or $y$ back to the same end can always be followed on an incident middle band, and reversals strictly inside a band simply follow its chain. For a same-side visit pair, the initial or final monotone part of the hidden track covers the whole excursion. This also handles the prefix and suffix outside the two boundaries. The unique indices at the cuts join the runs. In particular a passage with **one** complete traversal rules out the first hidden pair.

**2. The cost of ordinary escape.** The visible product graph is the original one with each edge subdivided by its band width. At a nonstation height every visible index lies strictly inside a single old edge. Its two neighbors are forced by the requested direction. Thus there is one chain per old product edge and a partial return cannot change the visible station tuple. We continue to use the vertex names in the table, with their old indices understood as station labels.

The two rows of an opposite-side link require the same outer distances $w_1,w_3$ and odd numbers of full middle traversals. The larger number of traversals suffices, since the other row can add pairs by retracing a middle band. The hidden track adds the lower bound $2m+1$ by step 1 and can match any larger odd number. The five main crossings are unavoidable. Four require three middle traversals from the visible pair and b–c requires $\max(3,2n+1)$. Adding the outer cost $E$ proves the formula for $D_m$. When $m\ge1$, one of the four ordinary crossings in this construction uses exactly $2m+1$, ruling out $m+1$ at no extra cost.

**3. Locating a failed test.** For $C_0$ there must be an opposite-side passage with exactly one complete traversal of the middle band. In the upward case its old edge from level 2 to 3 must have a lower endpoint with a neighbor at level 1 and an upper endpoint with a neighbor at level 4. Partial returns cannot change the endpoints. The downward case gives the same condition. At both internal vertices each visible token has a neighbor in both directions and hence exactly one in each. The product vertices therefore have degree two. This is a straight corridor from old level 1 to 4, with no side entrance. It is precisely a link of original cost 3 in the table or diamond. Conversely going from $x-1$ to $y+1$ along any such corridor, in either direction, suffices.

Every eligible corridor is on the diamond. A complete escape using it must leave g and return to g. Call the two intermediate vertices at $h_4$ the upper corners and the vertex labeled $(11,1)$ at $h_1$ the far corner. Each arm from g to an upper corner has minimum cost $P_n$. Each arm from an upper corner to the far corner costs $P_0$.

* When $n=0$ the arms out of g are straight. A failed test must reach $y+1$ on the diamond, at least $w_1+w_2+1$ beats from g. Go directly there and retrace the route.
* When $n\ge1$ only the far arms are straight. A failed test must visit $x-1$ on one of them. From g the closest such point costs $P_n+w_3+w_2+1$ via its upper corner. Coming via the other arm and the far corner would cost $P_n+P_0+(w_1-1)$, no less. Go to the closest point and immediately return. The descent on the straight arm has already ruled out the hidden pair.

In each case reversibility bounds the return by the same minimum distance from below. The trip attaining this bound can be inserted into a shortest main route at g. This proves both branches of the test formula. The result at $n=0$ agrees with the [independent weighted certificate](../boards/discriminators.md#stretching-the-example).

**Finite checks.** The set search described below, run on the fully expanded unit tracks without compression, reproduced the common and separating minima for $n=0,\ldots,8$ and every $w\in\{1,2,3\}^6$ (6,561 layouts). For the same nine values of $n$, retaining the sets for both hidden tracks $m$ and $m+1$ also reproduced $C_m=D_m$ for $m=1,\ldots,4$ and $w\in\{1,2\}^6$ (2,304 comparisons). For example $n=2$ and $w=(1,4,2,7,6,3)$ give $D_0=D_1=111$ and $C_0=173$.

### Same optimal word, different internal multiplicity

Return to unit widths. Every shortest visible escape and every shortest escape with `32` takes the main path with its minimum crossing durations. The intermediate heights of each passage alternate, so its height word is forced. There is only one shortest observed word in either case.

For $n\ge1$ there are nevertheless $F_{2n}$ shortest visible index walks and $F_{2n}^2$ shortest index walks with `32`. Here $F_0=0,F_1=1$ and $F_{j+2}=F_{j+1}+F_j$. At $n=0$ both counts are one.

Only b–c can produce multiplicity. Each shorter length-five passage there must spend $2n+1$ internal steps getting between the ends of the four-position interior chain. The length-$q$ passage marches directly. Starting at one end of the four-position chain, the counts on its second and fourth positions after one step are $(1,0)$. Each two further steps send $(u,v)$ to $(2u+v,u+v)$, by enumerating one two-step walk at a time. The second coordinate after $n$ repetitions is $F_{2n}$ by the Fibonacci recurrence. The shorter A passage and the hidden track make independent choices, giving the square. On the other crossings a length-three passage has only two interior positions and its bounces are forced.

## Solo solution and failure modes

For $n=0$ the following words include their initial zero.

| Beats | Height word | Result |
|---:|---|---|
| 30 | `0123234323212323454323212323456` | Both machines escape |
| 36 | `0123234323212323454323212343212323456` | Only the visible pair escapes |

Both diamond choices give the same shortest diagnostic word. Its first forbidden `1234` ends on beat 26. The cheapest *prefix* exposing failure costs only 26 because the player reaches g after 23 beats. Stopping at the first jam changes the problem. For $n\ge1$ the corresponding prefix price is $D_0-7+q+3$. A mechanism that jams visibly cannot implement the two-player information rule without a way to conceal intermediate outcomes.

## Eight hidden machines and the minimax strategy

On the original pair $n=0$, every complete question is a comparison $m\le j$ with $j=b(w)$. Comparisons for $j=0,\ldots,6$ have minimum prices

| $j$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $C_j$ | 36 | 30 | 40 | 50 | 60 | 70 | 80 |

Use the 36-beat word for $j=0$. For $j\ge1$ follow the main path and extend each of its five crossings to $2j+3$ beats by alternating 2 and 3. This constructs every minimum-price question.

For an unknown integer in $[l,r]$ write $V(l,r)$ for the best worst-case budget. This is a [binary search with nonuniform costs](https://doi.org/10.1137/S0097539700381991). A useful question divides the remaining interval in two. Its price is paid regardless of the answer. Hence $V(l,l)=0$ and

$$
V(l,r)=\min_{l\le j<r}\left[C_j+\max(V(l,j),V(j+1,r))\right].
$$

By filling intervals in increasing order of length, the seven possible first questions give worst-case totals of **226, 210, 220, 200, 210, 190, 246** after optimal continuation.

1. Ask $m\le5$ for 70 beats.
2. If no, ask $m\le6$ for 80 and finish. If yes, ask $m\le3$ for 50.
3. On the remaining interval 4–5 ask $m\le4$ for 60. On 0–3 ask $m\le1$ for 30 and finish with the appropriate test at 0 or 2.

The worst bill is $70+50+30+40=190$. A three-question strategy must halve the eight possibilities exactly at every branch, costing 200 on its most expensive path. A fixed list needs every threshold to separate consecutive integers and costs 366. **Allowing a fourth question saves ten beats.**

## Independent checks and search scope

Two different in-memory calculations checked the base result. One used the boundary graph. The other tracked the complete set of possible local indices for each visible and hidden track after each height digit. Start each set at $\{0\}$. On the next digit $h$, replace each set $S$ by

$$
\{i\pm1:i\in S,\ i\pm1\text{ is a valid index of height }h\}.
$$

Discard a transition when either visible set empties. Keep an empty hidden set empty. Breadth-first search on tuples of these sets ends a word at its first 6. The least depths with a nonempty and empty hidden set separate the two outcomes. There were 101 reachable set tuples for the original three rows, one shortest accepted word and one shortest rejected visible escape. For contrast, the visible index graph has 46 reachable tuples and 48 undirected edges, while adding `32` gives 78 and 98.

For a repeatable census, generate every turn code of length two or four over 1 through 5 with alternating strict comparisons $t_1>t_2<t_3>t_4$ where applicable. This gives 95 codes. Choose every unordered distinct visible pair. Keep the diagnostic track fixed at `32`, including cases where it duplicates a visible track. The two calculations agreed on $D_0,D_1,C_0$ for every pair.

| Outcome | Pairs |
|---|---:|
| Adding `32` raises the escape minimum | 3,654 |
| Same minimum, some shortest words disappear | 0 |
| Same minimum, only longer words disappear | 1 |
| Every visible escape word survives | 810 |
| **Total** | **4,465** |

The single delayed case was `3251 / 4132`. Extending the second row as above gave the infinite family. Direct enumeration for $n=0,\ldots,8$ also reproduced the word costs and shortest-index multiplicities. Uniqueness in the census concerns this catalogue and this one hidden track. The general threshold theorem assumes a plain height word, free reversal and a hidden track that repeats a single adjacent pair of turning heights. A hidden checkpoint or a rule forbidding backtracking changes its proof obligations.

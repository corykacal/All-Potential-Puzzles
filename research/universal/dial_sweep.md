# A continuous sweep through every compact puzzle

Encoding puzzles only at Cantor-set dial positions has a drawback. A path in the resulting configuration space cannot change the dial, since every connected subset of the Cantor set is a point. **One can fill the gaps so that every admissible seat lies on a continuous sweep from a single home to a single finish.** The dial moves strictly forward throughout. There is a price. Every such sweep has infinite total variation in every output coordinate, even for a single output.

Use the [closed-set compiler](compact_dial.md) with its ideal translation guides, arbitrary continuous contact profiles and touching allowed. Fix $n\ge1$, write $I=[0,1]$, and use the same $n+1$ variables $(t,x)\in I\times I^n$. Pinning $t$ selects a puzzle. A seat is a full configuration and its observed output is $x$. The compiler gives one seat for each allowed $(t,x)$, with continuous lifting. The construction below changes only the closed set supplied to the compiler.

## The sweep theorem

There is a compact set $A\subset I\times I^n$ with the following properties.

* Each compact subset of $I^n$ occurs as some fiber $A_t=\{x:(t,x)\in A\}$. The active dial interval is $[0,7/8]$. Beyond it the fiber is empty.
* At both ends of the active interval the only output is the origin. For every $(t_0,x_0)\in A$ there is a continuous choice $x(t)\in A_t$ on the entire active interval with $x(t_0)=x_0$.
* The projection onto the active interval is open in the relative topologies. The nonempty fibers vary continuously in Hausdorff distance. The full unpinned space is path connected.

In particular a disconnected puzzle can be reached from either side of its dial setting, one chosen seat at a time. A sweep can depend on the desired seat. Pinning the dial again restricts motion to the selected puzzle, which may have no nonconstant paths.

### Coding every compact set

Put a scaled middle-thirds Cantor set $C$ in $[1/4,3/4]$, including both endpoints. A dial position $c\in C$ specifies an infinite bit string by its Cantor digits. Subdivide $I^n$ into its $B=2^n$ closed dyadic children, then subdivide each child the same way indefinitely. Give each node of this tree a block of $B$ bits in breadth-first order, starting with the root. The ones in the block specify permitted children. Treat an all-zero block as permission for every child.

Introduce a second address $v\in V=\{1,\ldots,B\}^{\mathbb N}$ **only in the proof**. Starting at the root, follow the child requested by the next symbol of $v$ when permitted. Otherwise take the least permitted child. The nested closed cubes shrink to one point $p(c,v)$. The map is jointly continuous. A finite number of digits in both addresses fixes the first $m$ steps, hence determines the output to within $2^{-m}$ in sup norm.

Given a nonempty compact $X$, at each node meeting $X$ permit exactly the children meeting $X$. Use arbitrary blocks elsewhere. Along every resulting branch the nested cubes meet $X$, so the limit belongs to $X$ by closedness. Conversely each $x\in X$ lies along some permitted branch, even on a dyadic boundary. Thus the range of $p(c,\cdot)$ is exactly $X$.

### Bridges across the gaps

For a complementary gap $(a,b)$ inside $[1/4,3/4]$, use the same witness $v$ at both ends. Set

$$
p(t,v)=\frac{b-t}{b-a}p(a,v)+\frac{t-a}{b-a}p(b,v).
$$

On $[0,1/4]$ interpolate from the origin to $p(1/4,v)$, and on $[3/4,7/8]$ interpolate from $p(3/4,v)$ back to the origin. Convexity keeps all values in $I^n$.

This extension is jointly continuous. Each fixed closed gap has the stated endpoint limits. For a sequence approaching a Cantor point through distinct gaps, their lengths tend to zero. Both endpoints approach that same point, so both terms being interpolated have the same limit as the witness converges. These cases suffice by taking subsequences.

Define
$$
A=\{(t,p(t,v)):0\le t\le7/8,\ v\in V\}.
$$
This is a compact image of a compact product. Only $A$ is compiled. Different witnesses for one point do not give different seats. Holding a witness fixed produces the promised sweep. Its lift is continuous because the compiler gives a homeomorphism under projection.

For an open set of seats and any one seat in it, the sweep through that seat stays in the open set for nearby dial values. This proves openness. The Hausdorff distance between any two active fibers is at most $\sup_{v\in V}\|p(t,v)-p(t',v)\|_\infty$, tending to zero by uniform continuity. The same argument applies to the lifted seats. All sweeps meet at home, giving path connectivity.

## Finite dial travel, infinite output travel

A continuous sweep can use $7/8$ units of dial travel. No bound on speed or total motion of the remaining bodies is imposed.

**Singletons already suffice in dimension at least two.** Any play visiting a setting for every singleton must hit all $(m+1)^n$ points of the grid $\{0,1/m,\ldots,1\}^n$. List their first visits chronologically. Each consecutive pair differs by at least $1/m$ in sup norm. Hence the output variation is at least $((m+1)^n-1)/m$ for every $m$. This diverges for $n\ge2$, regardless of dial order.

**Two-point settings force infinite variation in each coordinate for every $n\ge1$.** Fix one coordinate and write $h$ for its continuous history on a compact time interval. For any two distinct levels $a,b\in I$, consider the puzzle consisting of the two points with that coordinate $a,b$ and every other coordinate zero. Visiting this setting consumes at least one time at level $a$ or $b$. Different unordered pairs consume distinct times because the dial has just one fiber at any given time.

Let $D_m$ consist of levels visited at most $m$ times. For any $r$ distinct levels in $D_m$, the pair settings among them require
$$
\binom r2\le mr.
$$
Therefore $|D_m|\le2m+1$. Apart from the countable union of these finite sets, **every level is visited infinitely often**.

If $h$ had bounded variation, its time graph would be a rectifiable simple arc, with length bounded by elapsed time plus variation. [Banach's intersection-count theorem](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/7/0/92575/sur-les-lignes-rectifiables-et-les-surfaces-dont-l-aire-est-finie) implies that the horizontal line intersection counts of such an arc are integrable. Here they are infinite almost everywhere in $I$, a contradiction. This applies separately to every coordinate and to any continuous play visiting a setting for every such pair, even with reversals and pauses.

[Owen and Power](https://academic.oup.com/blms/article-abstract/41/6/1105/297089) obtain arbitrary continuous plane curves as motions of a joint of an infinite linkage. [King, Theorem 1.2](https://arxiv.org/pdf/math/9811138#page=3) realizes compact quasialgebraic sets as configuration spaces using cabled linkages. Here the variable is a pinned scalar within a fixed mechanism whose surfaces may contain infinitely fine features. The bridge argument is topological. It gives no finite-travel protocol, force law, machining tolerances or physical trial.

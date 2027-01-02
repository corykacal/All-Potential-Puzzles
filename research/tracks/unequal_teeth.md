# Can a precise master compensate for a rough mating piece?

Yes, in a specific limiting regime. If both the master and the gap are exact, there is **no finite bound on the number of ordered levels** a lane can distinguish under pure relative error on the other side, provided the error is below one. The required minimum tooth shrinks geometrically. This statement fails for a fixed minimum feature size. The distinction matters when moving from an abstract puzzle algorithm to a physical specification.

Use the [registered comb model](../puzzles/comb_fit.md). Normalize the gap to one. Each left tooth has relative error at most $p$, each right tooth at most $q$, and the gap at most $\eta$. All three lie in $[0,1)$. Bounds are independent. Require strictly positive clearance for intended pairs and strictly positive interference for excluded pairs, each throughout the error box.

## An exact level count

Absorb the high tooth errors into $x=(1+p)a$ and $y=(1+q)b$ for nominal teeth $a,b$. Define

$$T=1-\eta,\quad V=1+\eta,\quad
\alpha=\frac{1-p}{1+p},\quad \beta=\frac{1-q}{1+q}.$$

An intended pair needs $x+y<T$ in every lane. An excluded pair needs a witness $\alpha x+\beta y>V$. Put

$$f(x)=\frac{V-\beta T+\beta x}{\alpha}.$$

**The effective number of levels is the first positive integer $R$ with $f^R(0)\ge T$, or infinity if no such integer exists.** The minimum number of lanes is the minimum number of Ferrers supertables of that height whose intersection is the target relation. As before assume that every piece has a partner.

To prove necessity, take the consecutive intervals with endpoints $0,f(0),f^2(0),\ldots$ up to $T$ in the finite case. The map is increasing and $f(x)\ge x$ throughout $[0,T]$. Every left coordinate lies in $(0,T)$. For a given bin include all columns required by this bin or any higher bin. This gives nested neighborhoods containing all intended pairs. If row $i$ now admits column $j$, some row $k$ in this or a higher bin requires that column. Thus $x_i\le f(x_k)$, and

$$\alpha x_i+\beta y_j\le V-\beta T+\beta x_k+\beta y_j<V.$$

Consequently no witness is lost. If the level bound is infinite, simply use the order of the actual $x$ values. The same argument applies.

For sufficiency let $r$ be the desired finite height. Since $f^{r-1}(0)<T$, one can choose a small positive $s$ with $x_0=s$ and $x_{i+1}=f(x_i)+s$ still giving $x_{r-1}<T$. Use right height $y_j=T-x_j-e$ for the last allowed rank $j$, choosing $0<e<\min(T-x_{r-1},\alpha s/\beta)$. Every allowed comparison has positive clearance. At the very next rank the worst interference is $\alpha s-\beta e>0$. Larger ranks reject too. Divide by $1+p$ and $1+q$ to recover the nominal heights. ∎

For identical error bounds the increments are constant. When $\alpha\ne\beta$ and $A=V-\alpha T$ and $B=V-\beta T$ are both positive, the finite answer is

$$R=\left\lceil\frac{\log(A/B)}{\log(\beta/\alpha)}\right\rceil.$$

Indeed $B+(\beta-\alpha)f(x)=(\beta/\alpha)(B+(\beta-\alpha)x)$. Compare the values at $0$ and $T$. Rounding a logarithm numerically near an integer risks an off-by-one error. Iterating the rational affine map is exact for rational data.

## The precise master limit

Suppose $\eta=p=0$ and $q>0$. Then $\alpha=T=V=1$ and $f^r(0)=1-\beta^r<1$ at every finite rank. For an explicit construction take $0<c<\beta$, $0<t<1$ and $c/\beta<\lambda<1$. Use

$$x_i=1-tc^i,\qquad y_i=\lambda t c^i.$$

A matching pair has sum $1-(1-\lambda)tc^i<1$. The next left tooth against this right tooth gives worst sum $1+(\beta\lambda-c)tc^i>1$. Thus every finite number of levels works. Exchanging left and right gives the opposite regime. If all errors vanish, arbitrary finite height is immediate.

For instance, take $q=1/3$, so $\beta=1/2$, and choose $c=1/3,\ t=1/2,\ \lambda=3/4$. Four nominal left teeth are $1/2,5/6,17/18,53/54$. Their right partners are $9/32,3/32,1/32,1/96$. Adjacent required rejections still interfere at the low extreme. The smallest feature is already about one percent of the gap.

A positive minimum worst-case right height $m$ in the high-error normalization forces $x_{r-1}<1-m$. But the rejected neighboring comparisons require $x_{r-1}>1-\beta^{r-1}$ for $r>1$. Hence $m<\beta^{r-1}$. The count becomes finite. The grid version in [comb fit](../puzzles/comb_fit.md) handles a symmetric, discrete version of this same obstruction.

This is an analytical extension. The current compiler accepts one common tooth error. None of these claims covers elastic insertion, automatic calibration or slippage between lanes.

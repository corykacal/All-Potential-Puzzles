# Infinite survival from one prescribed point

**Claim.** Given a single closed rational polytope $R\subseteq[0,1]^{2d}$, it is undecidable whether there is an infinite sequence of **real** states from $y_0=0$ with $(y_k,y_{k+1})\in R$. Seven state coordinates suffice, even for full-dimensional $R$. The problem is complete for complements of recursively enumerable sets.

This is the survival problem used in the [integer-budget reduction](../gates/two_integer.md). The construction below uses one list of weak linear inequalities, no tests on integer coordinates and no branching choice between separate polytopes. The start is fixed across all inputs. The transition polytope varies.

## Why the initial condition matters

[Karimov, Ouaknine and Worrell](https://arxiv.org/pdf/2612.11770#page=1) decide whether **every** execution from **every** initial state terminates. [Wang and Tan, Theorem 1](https://arxiv.org/pdf/2612.23692#page=2) give an NP upper bound for real nontermination with the same free start. For a bounded closed convex relation, a free start even reduces to testing whether $(y,y)\in R$ for some $y$. Average the first $n$ transitions. Their two mean endpoints differ by $(y_n-y_0)/n$, so any limit point is diagonal.

For a prescribed start, existence of paths of all finite lengths implies existence of one infinite real path by compactness. Each finite test is a rational linear program. Consequently failure can be enumerated. Compactness does not require the infinite trajectory itself to be rational.

## A machine with a test on the next minimum

Use the fixed universal machine and separated rational rectangles in [the planar encoding](../gates/two_prior.md#a-planar-machine-with-separated-cases). Its finite input gives $c=(0,0,v_0/2,1/2)$. Until a halt the code has $0\le u<1$ and $0\le v\le1/2$. The first halt has $(u,v)=(2,0)$.

Take the [four lists of linear forms](../gates/two_prior.md#four-positive-channels) representing $B,B+F_1,B+F_2,B+w$ in differences $(x_1-x_0,x_2-x_0,x_3-x_0)$. Omit the extra halt form. Every coefficient row has sum zero. Add the same row $K(1,5,1,1)$ to each form and divide by $8K$. Choose the positive integer $K$ larger than every absolute original coefficient. Each resulting row $a$ has sum one, positive coefficients and $a_1>1/2$.

Write $A_i$ for these fixed finite lists, $P_i(x)=\min_{a\in A_i}a\cdot x$ and $V_k=P^k c$. Through the first halt the differences of $V_k$ against its coordinate zero are
$$
 \tfrac12(8K)^{-k}(u_k,v_k,1).
$$
This follows by the same cancellation of the common row and $B$ at every step. In particular

* At a running step $k$, coordinate three is a maximum. Thus $(V_k)_3\ge\min_i(V_N)_i$ for every $N\ge k$, since every new value lies between the previous minimum and maximum.
* At the first halt $r$, every action has $a\cdot V_r>(V_r)_3$. Indeed the normalized differences are $(0,2,0,1)$ and $2a_1+a_3>1$. Therefore $\min_i(V_{r+1})_i>(V_r)_3$.

These are finite inequalities. No rate of convergence or infinite-horizon optimization is needed.

## One polytope, two directions of propagation

A state consists of a scalar $s$, four numbers $x\in[0,1]^4$ and a probability distribution $p$ on four states. Store only the first three probabilities, with the fourth given by subtraction. The all-zero stored state is a legal initial point.

Define a fixed rational polytope of distribution pairs by
$$
 Q=\operatorname{conv}\{(a,e_i):0\le i<4,\ a\in A_i\}.
$$
Here $e_i$ is the unit distribution concentrated at $i$. Then $(p,p')\in Q$ implies $p\cdot v\ge p'\cdot P(v)$ for every vector $v$. For any prescribed $v,p'$ equality is attainable by putting weight $p'_i$ on a minimizing action of state $i$.

Use the convex hull of the following two rational polytopes of transitions.

* **Start.** From the stored zero state, choose any distribution $p_0$ and enter $s=1/2$ with
$$
 x_0=\tfrac12(\mathbf1+c-(p_0\cdot c)\mathbf1).
$$
* **Continue.** Require $s=s'=1/2$, $(p,p')\in Q$, $x_3\ge1/2$ and $0\le x'_i\le a\cdot x$ for every $i$ and every $a\in A_i$. Here $x_3$ denotes the current coordinate with index three.

A convex combination with source flag zero consists entirely of start transitions. A source flag of one half forces only continuation transitions. Every target flag is one half. This proves that the convex hull introduces no unintended choices on paths from the required point. Vertex enumeration and convex hull conversion give one finite rational inequality system. Only the start formula depends on $c$.

**Exact finite test.** One start and $N$ continuations are feasible if and only if
$$
 \min_i(V_N)_i\ \le\ (V_k)_3 \quad\text{for every }0\le k<N .
$$

Indeed any distribution sequence satisfies
$$
 p_0\cdot c \ \ge\ p_1\cdot V_1\ \ge\cdots\ge\ p_N\cdot V_N
 \ \ge\ \min_i(V_N)_i .
$$
Equality throughout is achievable by choosing the final minimizing unit distribution and working backwards in $Q$. In the forward direction every feasible sequence satisfies
$$
 x_k\le\tfrac12(\mathbf1+V_k-(p_0\cdot c)\mathbf1)
$$
by monotonicity, positive homogeneity and preservation of constant shifts by $P$. Equality is achievable by taking each largest permitted successor. These values are in the cube since $0\le c_i,(V_k)_i\le1/2$. The guard on coordinate three gives precisely the displayed test. The backward and forward choices share only the initial scalar $p_0\cdot c$, so both equalities can be realized on the same path.

A machine first halting at step $r$ admits $r+1$ transitions including the start, but cannot take $r+2$. A nonhalting machine admits every finite length. Compactness and the classical [universal machine reduction](../gates/two_prior.md#a-planar-machine-with-separated-cases) prove the claim for this polytope.

## Lean coverage

[Survival](../../proofs/Survival.lean) proves the finite comparison for the eight-coordinate version with its flag. It works over an abstract ordered scalar model with the required laws for shifting and mixing. Distributions are finite mixtures. The proof constructs the backward choices, bounds forward values, characterizes every feasible horizon and proves the first failure from the specified running and jump conditions. It also shows that the running condition forever implies every finite length is feasible.

The scalar laws and their real instantiation, the program generating those jumps, the encoding by a convex hull, compactness and the reductions to fewer coordinates or physical openings require separate justification. In particular this module makes no claim to a formal proof of undecidability.

## Seven coordinates with interior

We can remove the flag, retain the exact first failure and obtain a full-dimensional relation. In the rest of this section subscripts on $p$ and $x$ label components of a single state.

Use only $(x,p)$ and label the four components of $p$ from zero to three. Store
$$
 (\mathbf1-x,\ p_1,\ p_2,\ 1-p_3/3)\in[0,1]^7,\qquad p_0=1-p_1-p_2-p_3.
$$
At a source the entry $p_0$ can be negative. Every target still has a genuine probability distribution. The initial stored zero means $x=\mathbf1$ and $p=3e_3-2e_0$.

Form the convex hull of three transition sets.

1. From this initial point allow exactly the former start targets with the flag dropped.
2. Use the former continuation set without flags, with both distributions genuine.
3. Include all $x\in[3/4,1]^4$ and $x'\in[0,1/4]^4$ with $p_1,p_2\in[0,1]$, $2\le p_3\le5/2$ and arbitrary genuine $p'$. This set has interior in fourteen coordinates.

The initial $p_3=3$ forces only the first kind of transition. After that, mixtures are possible. Nevertheless every transition in the hull obeys $x_3\ge1/2$ and $x'\le P(x)$. For start transitions the latter follows from $x=\mathbf1$. The third set obeys it because each action is an average.

Also, through the first halt,
$$
 p\cdot V_k\ge p'\cdot V_{k+1}
$$
holds on the entire hull. On genuine continuation transitions this is the definition of $Q$. For the other two sets, write $V_k=b\mathbf1+h(0,u_k,v_k,1)$ with $h>0$. Then $p\cdot V_k\ge b+2h$ because $p_1,p_2\ge0$ and $p_3\ge2$. Every component of $V_{k+1}$ is at most $b+2h$. The inequality is linear in the pair, so it survives mixtures.

Consequently all inequalities proving impossibility at the first failed horizon remain valid. Every formerly feasible path still works. This gives the seven-coordinate bound without attributing any discrete branching power to a convex hull.

**One halfspace separates the two outcomes.** Form $R_0$ as above but omit the guard $x_3\ge1/2$ from the continuation set before taking the hull. Then take $R_1=R_0\cap\{x_3\ge1/2\}$, applying the guard after taking the hull. Every transition in $R_1$ still satisfies the inequalities used to prove impossibility, while all the earlier witnesses survive. Thus $R_1$ gives exactly the same halting test. Both relations have interior by the third set.

In $R_0$ alone one can always continue forever. Choose one action at each of the four Markov states and let $p$ be a stationary distribution of their stochastic matrix. Such a distribution exists by averaging successive distributions and taking a limit point. Then $(p,p)\in Q$. Launch with this distribution and choose $x'=0$ on every subsequent step. This one-cut pair is useful for the [two-opening construction](../gates/two_integer.md).

## Decidable cases

**Positive slack restores a finite test.** Write an arbitrary relation as $Ax+By\le b$ in the unit cube, treating cube bounds separately. For a prescribed start let $t_N$ be the greatest uniform margin in $Ax+By\le b-t\mathbf1$ along $N$ transitions. Put $M=\max_i\|B_i\|_1$. The corresponding infinite optimum satisfies
$$
 t_N-M/N\ \le\ t_\infty\ \le\ t_N .
$$
For a maximizing finite path $y_0,\ldots,y_N$, use
$$
 z_k=\tfrac1N\sum_{i<k} y_i+(1-k/N)y_k,\qquad 0\le k\le N.
$$
Apply the same weights to the given transitions at $i<k$ and at $k$. The source is $z_k$ and the target differs from $z_{k+1}$ by $(y_{k+1}-y_0)/N$. Also $z_N=z_{N-1}$. Thus the last adjusted transition can repeat forever. The bound follows, and the scalar constraint $y\ge x$ from zero attains the width $1/N$. A promise $|t_\infty|\ge\varepsilon>0$ needs just one linear program with $N>M/\varepsilon$. Exact simulation relies on the zero-margin boundary.

**One state coordinate.** The set of surviving starts is compact and convex, hence an interval if nonempty. Test by linear programming for $a\le y_0\le b$ and successors of $a,b$ in $[a,b]$. Interpolation gives a successor inside the interval for every point of it. Conversely the endpoints of the survival interval witness feasibility. This argument does not settle the intermediate dimensions.

## Small independent check

Substitute the [doubling example](../gates/two_prior.md#reproducible-small-example) with input $v=2^{-n}$ and common row $(4,20,4,4)$ before division by 32. The test coordinate first falls below every next value at $r=n+1$. This direct rational LP uses four $x$ variables and five convex weights for each step, with a final four $x$ variables. Each step's weights describe one point of $Q$. Adjacent steps must agree on the intervening distribution. The test uses no precomputed optimal distribution or value sequence.

~~~python
from fractions import Fraction as Q
from lab.convex_words import simplex

A = [(i, tuple(Q(v,32) for v in a)) for i,a in [
     (0,(4,20,4,4)), (1,(2,20,6,4)), (2,(2,20,6,4)),
     (2,(3,20,4,5)), (3,(3,20,4,5))]]

def feasible(n,N):
    c = (0,0,Q(1,2**(n+1)),Q(1,2))
    rows = []
    size = 9*N+4
    def test(entries,b,eq=False):
        v = [0]*size
        for j,t in entries:
            v[j] += t
        rows.append((v,b))
        if eq:
            rows.append(([-t for t in v],-b))
    for i in range(4):
        test([(i,2)]+[(4+j,sum(a[l]*c[l] for l in range(4)))
                       for j,(_,a) in enumerate(A)],1+c[i],True)
    for h in range(0,9*N,9):
        test([(h+3,-2)],-1)
        test([(h+4+j,1) for j in range(5)],1,True)
        for i,a in A:
            test([(h+9+i,1)]+[(h+l,-a[l]) for l in range(4)],0)
        if h+9 < 9*N:
            for i in range(4):
                test([(h+4+j,1) for j,(t,a) in enumerate(A) if t==i]+
                     [(h+13+j,-a[i]) for j,(_,a) in enumerate(A)],0,True)
    return simplex(rows,[0]*size) is not None

for n in range(4):
    assert feasible(n,n+1) and not feasible(n,n+2)
~~~

The eight feasibility checks passed. They exercise the two directions of propagation and exact guards on a finite example.

The construction is a mathematical reduction. No priority claim, formal verification of the entire proof or physical realization at arbitrary precision is implied.

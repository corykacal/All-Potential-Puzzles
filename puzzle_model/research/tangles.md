# Puzzles where the order of motion matters

A piece can return to precisely the same position having changed what it can accomplish. In **Reprise**, a loop changes the record from **ab** to **ba**. Only the second record lets the player finish. Both have exactly one of each letter.

These are mathematical designs and checks for the discovery project. The proofs apply to the rules below. Enforcing a rule with hardware needs a separate argument. The examples are proposals, with no claim of historical priority or measured human difficulty.

| Puzzle | Cost unit | Ignoring the record | Requiring an empty record |
| --- | --- | ---: | ---: |
| Echo | shared step | 8 | 12 |
| Reprise | shared step | 15 | 23 |
| Reprise with one gate moved | shared step | 15 | impossible |
| Afterimage, depth 3 | letter crossing, including exit | 1 | 58 |

## A reversible mechanism with a memory

Let a finite graph describe the positions a mechanism can occupy. An oriented edge carries a nonnegative integer cost and a letter, or no letter. In the reversible version the return edge has the same cost and the inverse letter. Uppercase denotes inverse, so **A** undoes **a** and **a** undoes **A**. The inverse of a whole word reverses its order and inverts every letter.

Start with an empty stack. On receiving a letter, erase the top letter if it is its inverse. Otherwise put the new letter on top. A silent move leaves the stack alone. Finish at the target with an empty stack. Unless stated otherwise, letters affect acceptance only. The geometry never asks what is on the stack.

This is the free group on the gate names. The stack gives a unique reduced record. Indeed, applying a letter followed by its inverse restores **any** reduced stack, whether the first operation pushed or popped. Deleting adjacent inverse pairs anywhere therefore preserves the final stack. Processing an already reduced word from empty returns that word.

The word **abAB** has zero net count for each letter but is already reduced. **abBA** reduces to empty. The difference survives even when every individual register, winding count or parity bit agrees.

### When the record describes actual topology

For a point moving in a plane with fixed punctures, draw disjoint cuts from the punctures to infinity that leave a simply connected cut region. Record signed transverse crossings in order. For a loop based away from the cuts, an empty reduced record is equivalent to contractibility. For paths between fixed endpoints, close against the reverse of a specified reference path. Changing endpoints or the reference can change the test. See [Erickson on crossing sequences](https://jeffe.cs.illinois.edu/teaching/comptop/2023/notes/03-homotopy-testing.html) and [Demaine et al. on picture hanging, §3.2](https://erikdemaine.org/papers/PictureHanging_TOCS/paper.pdf#page=6).

This model allows self-intersections of the moving trace during a deformation. A classical knot is an embedded closed curve in three dimensions, with equivalence by ambient isotopy. A wire's thickness, finite tether length, friction, an open end escaping over a post and obstacles that move all need separate treatment. [Zhang's knot theory notes](https://www.melissa-zhang.com/Teaching/2024-FA/khnotes.pdf#page=3) describe the embedding requirement.

## Exact solutions without bounding the record

For each ordered pair of vertices let $D(i,j)$ be the least cost of a walk whose record reduces to empty, or $\infty$ if none exists. Positions may repeat. Splitting a multi-letter edge into a private chain is valid when the internal points have no other exits, the letters retain their order and the chain costs sum to the original cost. Reverse traversal reads the inverse chain.

The neutral words have grammar

$$
S \to \varepsilon \mid SS \mid x S x^{-1}
$$

where $x$ ranges over **both orientations** of every letter. Every production preserves neutrality. Conversely, the first letter of a nonempty neutral word must eventually pop. Everything between that letter and its pop reduces to empty, as does the suffix. This proves completeness by induction. See [Husfeldt on the two-sided Dyck language](https://www.brics.dk/DS/97/3/BRICS-DS-97-3.pdf#page=70) and [Barrett, Jacob and Marathe on grammar-constrained shortest walks, §5.3](https://wwwmayr.in.tum.de/personen/jacob/Publications/regpath.pdf#page=9).

### A certificate that fits in a finite table

An independent checker can verify a proposed lower table $L$ with entries in the nonnegative integers or $\infty$. Check every instance of the following rules, with $\infty+c=\infty$.

| Condition | Required inequality |
| --- | --- |
| Empty walk | $L(i,i)=0$ |
| Silent edge $i\to j$ of cost $p$ | $L(i,j)\le p$ |
| Any three vertices | $L(i,k)\le L(i,j)+L(j,k)$ |
| Edges $i\to j$ and $k\to l$ with inverse letters and costs $p,q$ | $L(i,l)\le p+L(j,k)+q$ |

Induction on the grammar, treating silent edges as neutral leaves, proves that every neutral walk from $i$ to $j$ costs at least $L(i,j)$. Thus an infinite entry rules out all such walks. For a finite optimum supply a legal neutral walk of matching cost. A derivation using concatenations and inverse enclosures can share repeated subproofs instead of expanding a long walk.

To find the table, start with infinity everywhere, insert the diagonal and silent edges, then repeatedly lower entries using the last two rules until none changes. Each finite value obtained this way has a witness, and each pair can decrease only finitely often after first becoming finite. At termination the inequalities give the converse bound, hence equality. Arbitrary fixed points alone do not certify distances. An all-zero table passes all lower checks.

### A smaller certificate for blocked reversible puzzles

Partition the vertices. Merge the ends of every silent edge. Whenever equally labelled edges leave vertices in one class, merge their destinations. Include the reverse edges. Continue to stability.

Each merge is justified by a neutral walk. In the second rule, reverse the first edge, walk neutrally between the sources, then follow the second edge. Conversely every neutral walk stays within one class **at its endpoints**, by induction on the grammar. For an inverse enclosure use the first edge and the reverse of the last. Any stable partition separating start and finish therefore proves impossibility. These folds discard distances. They require reversibility, while the table above works for directed graphs too. Compare [Kapovich and Myasnikov on Stallings folding](https://arxiv.org/abs/math/0202285).

## Two tracks with a common height

Write two rows of heights on paper. Place one marker at index zero in each row. On every paid step, move each marker one index forward or backward. Their new heights must agree. Both markers must reach their last indices. A gate at index $i$ emits its printed letter on the crossing from $i$ to $i+1$, and the inverse on return. All other edges are silent. The two rows' marked height bands are disjoint in these examples, so a step emits at most one letter.

Each row carries a letter and its inverse on different edges. On any completed walk, each index boundary is crossed one more time forward than backward. Thus **every** finish passes a net-count test.

### Echo forces a longer route

| Row | Heights in index order | Forward gates |
| --- | --- | --- |
| P | 0 1 2 3 2 1 2 3 4 | 0 emits a, 2 emits A |
| Q | 0 1 2 3 2 1 2 3 4 | 1 emits b, 4 emits B |

Stepping forward together gives **abAB** in eight steps. The following twelve-step walk spells **abAaBA**, which clears. Pairs are row indices.

    (0,0) (1,1) (2,2) (3,3) (2,4) (1,5) (2,6)
    (3,7) (4,6) (5,5) (6,6) (7,7) (8,8)

**Proof for a family.** Let both rows climb from 0 to $u$, descend to $v$, then climb to $H$ by unit steps. Require $1\le v<u<H$ and $d=u-v\ge2$. Place P's gates at $0,u-1$ and Q's at $v,u+d-1$, in the same letter order as above.

Number the three monotone runs 0, 1, 2. A pair of runs gives one corridor where their heights overlap. The nine run pairs account for the whole graph. Run pair 00 leads from the start to $(u,u)$ in $u$ steps. Run pair 22 leads from $(u+d,u+d)$ to the end in $H-v$ steps. The three bridges between those junctions are as follows.

| Run pairs on the bridge | Bridge length | Record of the entire route |
| --- | ---: | --- |
| 11 | $d$ | abAB |
| 01, 02, 12 | $3d$ | abAaBA |
| 10, 20, 21 | $3d$ | abABbB |

Immediate reversals can be deleted without changing the reduced record. A walk using only the short bridge then has just the failing direct route. Any other reduced walk must traverse a long bridge. Hence the ordinary minimum is $H+2d$ and the neutral minimum is $H+4d$.

## Reprise requires returning to a position

| Row | Heights in index order | Forward gates |
| --- | --- | --- |
| P | 0 1 2 3 4 3 2 3 4 5 | 0 emits a, 5 emits A |
| Q | 0 1 2 3 4 3 2 1 2 3 4 5 | 3 emits b, 10 emits B |

The prefix and tail form a 15-step route with record **abAB**. Insert the loop once between them for a 23-step solution.

    Prefix   (0,0) (1,1) (2,2) (3,3) (4,4)
    Loop     (5,3) (6,2) (7,3) (8,4) (7,5) (6,6) (5,5) (4,4)
    Tail     (3,5) (2,6) (1,7) (2,8) (3,9) (4,10)
             (5,9) (6,8) (7,9) (8,10) (9,11)

The prefix leaves **ab**. The loop emits **BAba**, leaving **ba**. The tail emits **AB**, clearing the stack. A solver marking position $(4,4)$ permanently visited after the prefix loses the solution.

**Proof for a family.** Use P with turns $u,v$ and Q with turns $u,w$, where $1\le w<v<u<H$, $d=u-v\ge2$ and $e=u-w$. Place P's gates at $0,u+d-1$ and Q's at $u-1,H+2e-1$. The nine run pairs now form two tails and one loop.

| Segment | Run pairs | Length | Record |
| --- | --- | ---: | --- |
| Prefix to $(u,u)$ | 00 | $u$ | ab |
| Loop back to $(u,u)$ | 10, 20, 21, 11 | $4d$ | BAba |
| Tail to the target | 01, 02, 12, 22 | $2e+d+H-v$ | AB |

For example, the loop passes through $(u+d,v)$, $(u+2d,u)$ and $(u+d,u+d)$ before returning to the junction. Each of its four corridors spans the height range from $v$ to $u$. On the tail the first two corridors span $w$ to $u$, the third spans $v$ to $u$, and the last spans $v$ to $H$. All other intermediate vertices have degree two. Deleting immediate reversals leaves a prefix, some whole turns around the loop, and a tail. Zero turns fail. One forward turn works. The ordinary minimum is $H+2d+2e$ and the neutral minimum is $H+6d+2e$.

**A blocked twin.** Move only Q's first gate from $u-1$ to $w$ (from 3 to 1 in the example). The prefix and tail keep the same letters. The loop never crosses Q's new first gate and emits **Aa**, which vanishes in either direction. Every walk to the finish now reduces to **abAB**. A one-gate change makes the puzzle impossible without changing the position graph or any net counts.

**Tabletop edition.** Use a four-place stack with two double-sided a/A tokens and two b/B tokens. Require a different move or backtracking if a token or space is unavailable. The winning route needs only two places. The restriction cannot improve the optimum, and the witness survives. It can exclude longer walks, so the bounded version and the unrestricted model need separate reachability claims.

## Afterimage gives exponential solutions with linear storage

Place a collection of reversible loop paths called petals at one hub. Each petal can be traversed in either direction. The only exit from a petal is at the hub. Travelling backward reads the inverse of its word. The exit from the hub is always available. A finish succeeds only if its final letter clears the stack.

For depth $n\ge0$ use letters $x_0,\ldots,x_n,b,c$. Write $[x,y]=xyx^{-1}y^{-1}$. Let $d_i=b$ for odd $i$ and $c$ for even $i$, and let $D_i$ name the corresponding petal $B$ or $C$.

| Path | Emitted word |
| --- | --- |
| $P_0,B,C$ | $x_0,b,c$ respectively |
| $P_i$, $1\le i\le n$ | $x_i[x_{i-1},d_i]^{-1}=x_i d_i x_{i-1}d_i^{-1}x_{i-1}^{-1}$ |
| Exit | $x_n^{-1}$ |

The goal is to produce $x_n$ at the hub. Traversing $P_n$ and exiting balances all letter counts. For $n>0$, the commutator left in the word makes that shortcut fail.

### An exact witness and a matching lower bound

Write $E_i$ in the alphabet of **petal names**, keeping it distinct from the emitted alphabet.

$$
E_0=P_0,\qquad E_i=P_i[E_{i-1},D_i].
$$

For example, $E_1=P_1 P_0 B P_0^{-1} B^{-1}$. Substituting the emitted words into $E_i$ gives $x_i$ by induction. Conversely, replacing each $x_i$ by $E_i$ and $b,c$ by $B,C$ in every petal's emitted word gives that original petal after reduction. These substitutions are inverse group maps. Every winning petal word must therefore reduce to $E_n$.

There is no cancellation in the displayed petal recursion. The first name of $E_{i-1}$ is $P_{i-1}$, and for $i>1$ its last name is $D_{i-1}^{-1}$, distinct from $D_i^{-1}$ because the anchors alternate. For $i=1$ the prior word is just $P_0$. This checks all joins, including the inverse copy. Alternation matters.

The minimum petal count before exit satisfies $L_0=1$, $L_i=2L_{i-1}+3$, giving $4\cdot2^n-3$. Count each emitted letter instead and the cost before exit satisfies $T_0=1$, $T_i=2T_{i-1}+7$. Adding the exit gives **$8\cdot2^n-6$ letter crossings**. Deleting inverse excursions can only lower either cost. If each letter is a separate gate inside a petal, a partial trip reversed before the next hub is also a removable excursion.

### How much of the record must fit

The minimum peak stack depth is 1 at depth zero and **$3n+2$** thereafter. The first $n$ petals of $E_n$ are $P_n P_{n-1}\ldots P_1$. The first fills five slots. At each join exactly one inverse pair cancels and the different anchors prevent further cancellation. This reaches $5+3(n-1)$.

For the upper bound let $M_i$ be the peak during $E_i$ from empty. After $P_i$ the stack has five letters. The first letter of $E_{i-1}$ removes the fifth. That first letter would stay at the bottom of a standalone $E_{i-1}$, since no later letter there names $x_{i-1}$. Thus the remaining excursion adds at most $M_{i-1}-1$ to the four slots. After $D_i$ the stack is $x_i d_i x_{i-1}$. The inverse copy retraces $E_{i-1}$ over the two-letter prefix $x_i d_i$, using at most $2+M_{i-1}$. The last anchor clears $d_i$. Hence $M_i\le\max(5,3+M_{i-1})$.

Any winning word reduces to the same petal sequence by deleting inverse excursions. Each deletion leaves later stack contents unchanged, so it cannot increase the peak. This proves that a smaller tray blocks **every** solution, even if more turns are allowed.

| Depth | Petals before exit | Letters including exit | Peak slots |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 2 | 1 |
| 1 | 5 | 10 | 5 |
| 2 | 13 | 26 | 8 |
| 3 | 29 | 58 | 11 |
| 4 | 61 | 122 | 14 |
| 12 | 16,381 | 32,762 | 38 |

The deck needs only $n+3$ different petal cards and an exit. Print each forward sequence, with reverse play reading backward and inverting each symbol. Count the stack after **every** letter. Exponential route length is a structural result. A player who recognizes the recursion may find the strategy quickly.

### A physical alphabet of just two symbols

The depth need not dictate how many types of sensors or tokens a design requires. Suppose there are $r$ letter names before counting inverses. Assign each name $i$ a distinct string of $k=\lceil\log_2 r\rceil$ characters from two new symbols $f,g$. Append $g$ to each string to make $t_i$. Replace letter $i$ with $t_i f t_i^{-1}$ and its inverse with $t_i f^{-1}t_i^{-1}$.

This preserves exactly which words clear. To see why, start with a nonempty reduced word and group runs of one name into nonzero powers. A run with exponent $m$ becomes $t_i f^m t_i^{-1}$. Between consecutive runs with different names the join $t_i^{-1}t_j$ loses their common prefix. Equal length and distinct strings leave nonempty remainders on both sides. The reduced join starts with $g^{-1}$ and ends with $g$, so the adjacent powers of $f$ survive. Thus no nonempty reduced word can become neutral.

With each replacement traversed as one forced sequence, the optimal number of original operations is unchanged and the number of raw letter events scales by $2k+3$. Stack occupancy must be rechecked under this encoding. It gives a two-symbol card edition, without requiring an automatic winding mechanism.

## Turning assembly graphs into new candidates

1. **Separate position from history.** Obtain a reversible graph of allowed operations with a stated cost. A disassembly graph is one possible input. [Chen et al.](https://sutd-cgl.github.io/supp/Publication/papers/2022-SIGGRAPH-High-LevelPuzzle.pdf) restrict their search to specified translations of voxelized parts. Freely rotating objects require additional moves or a proof excluding them.
2. **Find promising loops cheaply.** Choose a spanning tree from the start and let $p_v$ be the reduced word along its route to $v$. For each other directed edge $u\to v$ with label $x$, inspect $p_u x p_v^{-1}$. If all these words vanish, all routes to a position have the same record by telescoping. The terminal record then either blocks the goal or leaves the ordinary shortest distance unchanged. This is a [gain graph balance test](https://people.math.binghamton.edu/zaslav/Tpapers/ccb.pdf).
3. **Search for an order effect.** Prefer loops whose signed counts vanish but whose words survive. For a single loop attached to the unique route with prefix $p$ and suffix $q$, a solution needs $p c^k q=1$, where $c$ is the loop word and negative $k$ reverses it. Selecting a loop that emits $p^{-1}q^{-1}$ forces one extra lap when $pq$ is nontrivial. Reprise implements this rule.
4. **Try to invalidate the mapping.** Independent moves that can be continuously interchanged fill a square in configuration space. A continuous point trace avoiding fixed posts must read a neutral word around such a square, since its boundary contracts across the square. A proposed **abAB** on that boundary exposes a missing constraint or an extra game rule. See [Abrams and Ghrist on state complexes](https://www2.math.upenn.edu/~ghrist/preprints/IJRR.pdf). Testing squares alone cannot rule out all other shortcuts.
5. **Specify how a player observes the letters.** A manually updated stack makes the examples playable. A claim of automatic mechanical enforcement additionally needs gates that cannot be skipped, a forced order of observable crossings, an actual store of the record and a check at release. The same position after a loop cannot distinguish **ab** from **ba** without some extra physical state.

One useful rejection test is especially strong. In a planar embedded track with a point moving around fixed punctures, a simple closed route with zero winding about every puncture encloses none and contracts. Echo's direct and successful bridges together would form such a simple loop, yet their records differ by a nontrivial word. A flat drawing with literal posts alone cannot explain that order effect. A separate ledger or a more elaborate physical projection needs to supply it.

### Finite checks made during the study

These are reproducible test targets from in-memory enumeration. The analytic arguments above establish the general statements. No printer or hardware test was used.

* Vertex pairs were formed at equal heights and connected when both indices changed by one. Distances used unit step costs, including silent steps. The finite-entry counts include the diagonal and both orders. The finish was reversible for these counts.

| Test | Positions | Undirected edges | Finite entries of $D$ | Neutral distance to finish |
| --- | ---: | ---: | ---: | ---: |
| Echo | 19 | 20 | 113 | 12 |
| Reprise | 23 | 23 | 149 | 23 |
| Blocked twin | 23 | 23 | 211 | $\infty$ |

* Enumerating walks without immediate reversals up to the predicted winning length matched the three route words for all 165 legal Echo triples and 330 legal Reprise quadruples with $H\le12$. The blocked twins were checked through the same bound. Their impossibility follows from the loop proof, independently of that bound.
* For Reprise with four stack places, the initial component has 48 position-and-record pairs. Its only full stacks are **abAB** and **baBA**.
* Expanding Afterimage through depth 12 and cancelling letters one by one matched the petal count, letter count, peak and empty final stack at every depth. For large depths retain the recursive witness.

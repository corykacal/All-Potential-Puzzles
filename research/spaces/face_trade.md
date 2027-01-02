# How many switches can hide a hole from every k-control timing test?

Two seven-switch designs have 93 visible positions each, exactly 1,728 shortest solutions each, and the same numbers of solutions putting **any two chosen numbered switches and the gate in any prescribed three slots**. Yet in one puzzle a two-dimensional cycle in the space of monotone solutions fails to bound. In the other there is no such cycle. Seven switches are the minimum for this effect in the model below.

## The observations and the sharp threshold

Use the [gate puzzle](face_gate.md) with $n$ numbered switches and one gate G. Begin with G alone and end with all numbers and no gate. A position must be nonempty. When G is off every nonempty numbered subset works. When G is on, exactly the faces of a simplicial complex $L$ on the numbers work, including the empty face and all singletons. Every shortest solution is a permutation of the $n+1$ flips.

For every set of at most $k$ numbered labels, record the histogram of their **joint exact positions together with G** over all shortest solutions. Counts include multiplicities. Each histogram is a separate aggregate. Linking records from different histograms by a common run ID would give additional information.

**Theorem.** For every $k\ge1$, the least number of visible switches, counting G, for two such puzzles with identical observations and different homotopy types of monotone solution spaces is

$$
N(k)=\begin{cases}6&k=1,\\2k+3&k\ge2.\end{cases}
$$

At this size the designs below differ in the $k$th Betti number over the field of two elements. They also differ one dimension higher in the topology of the full configuration space. All pairs of switches are legal and all distances at shared positions agree. The [slice and transfer proof](face_path_space.md) identifies the space of monotone solutions with $|L|$ up to homotopy, including for the ideal guided mechanism under its stated assumptions. The full space has the homotopy type of the suspension of $|L|$.

## Exactly what the observations recover

For each size $s$ and label set $D$ of size at most $k$, let $c_s(D)$ count the size-$s$ faces containing $D$. The observations are equivalent to these numbers.

* Specify G at slot $s+1$ and require the labels in $D$ to precede it. Summing exact placements gives $s!(n-s)!\,c_s(D)$ for $s\ge1$. The empty face is already known.
* Conversely, for fixed slots let $U$ be the tracked numbers before G and $V$ those after it. By inclusion-exclusion the number of eligible faces is $\sum_{W\subseteq V}(-1)^{|W|}c_s(U\cup W)$. Multiply by $(s-|U|)!(n-s-|V|)!$ for the free positions. G first is always impossible.

If $s\le k$, the presence of each size-$s$ face is observed directly. If $n-s\le k$, require its entire complement to come after G at slot $s+1$. This tests that face alone. Thus $n\ge 2k+2$ is necessary for even a single difference. When $k=1,n=4$, only the edges can differ, with all degrees equal label by label. A nonempty symmetric difference consists of a four-cycle with alternating ownership, since at each vertex the two colors have equal degrees and total degree at most three. The only possible shared edges are its two diagonals. There is no common triangle, and a quarter turn carries one complex to the other (if only one diagonal is present, reflect across that diagonal instead). This rules out distinct topology at five switches.

At any differing size, cancel common faces. The two remaining block families are a classical combinatorial $k$-trade. [Ghorbani, Kamali, Khosrovshahi and Krotov, Lemma 4](https://arxiv.org/pdf/1810.02296#page=6) gives a lower bound of $2^k$ blocks per side and the product construction attaining it. Both examples below attain that bound in their only differing layer.

## The construction at the minimum for k at least two

Write $d=k+1$. Use $d$ pairs $(a_i,b_i)$ numbered $(1,2),(3,4),\ldots,(2d-1,2d)$. Put $F=\{a_1,\ldots,a_d\}$. Both designs allow every subset of size below $d$ and none above $d$ while G is on. At size $d$ use these rules.

1. Choose one number from each pair. Accept exactly those choices with an even number of $b$ labels on the even board and an odd number on the odd board.
2. On **both** boards also accept $(F\setminus\{a_j\})\cup\{b_i\}$ for $i\in\{1,2\}$ and $j\ne i$. These $2k$ sets contain a repeated pair and are disjoint from the first rule.

Every test of at most $k$ labels misses a pair. Exchanging the two choices in that pair bijects the even and odd transversals containing the tracked labels. The shared sets agree by definition. This proves equal histograms. Watching the first choices in order at slots $1,\ldots,d$ distinguishes the designs. The gate is forced next, leaving $d!$ completions on the even board and zero on the odd board.

### Why exactly one top cycle is hidden

Write $T_i=(F\setminus\{a_i\})\cup\{b_i\}$. In a mod-two top cycle every ridge (a face of size $d-1$) must occur evenly. Distinct selected transversals never share a ridge, since changing a single choice reverses parity.

Any transversal with at least two $b$ labels has a ridge retaining two of them, since $d\ge3$. No shared size-$d$ face contains such a ridge. Likewise a transversal containing any $b_i$ with $i>2$ has a private ridge retaining it. Their coefficients must vanish. The only remaining candidates are $F$ on the even board or $T_1,T_2$ on the odd board, along with the shared faces.

For fixed $i=1,2$, remove $a_i$ from a shared face indexed by $i,j$. The resulting ridge lies in exactly that shared face and $T_i$ among the remaining candidates. Thus all shared faces with index $i$ must have the coefficient of $T_i$, taken as zero when absent. On the even board this leaves only $F$, which cannot be a cycle. On the odd board each resulting block of faces is the boundary of the simplex on $F\cup\{b_i\}$ with its facet $F$ deleted. Both blocks have boundary $\partial F$. The only nonzero cycle is their sum. There are no higher cells in $L$ to fill it. This proves top Betti numbers zero and one.

### Try the seven-switch instance

For $k=2$ the four common triples are 125, 123, 345 and 134. Add 135, 245, 236, 146 for even or 235, 145, 136, 246 for odd. All 15 numbered pairs work while the gate is on. Thus there are $63+(1+6+15+8)=93$ states and $2\cdot6!+8(3!)^2=1,728$ shortest plays. Both generated layouts use 23 bars and 29 plates. Setting numbers 1, 3 and 5 high before releasing G works only on the even board. That extra observation reveals what all two-number histograms miss.

## An alternative with one extra number

For $k\ge1$ take the same pairs and one additional number $x$. Allow every partial choice of at most $k$ numbers from distinct pairs, and the full choices of the selected parity. Add $x$ together with every proper subset of $F$ on both boards. This version achieves the minimum for $k=1$. For larger $k$ its list of forbidden groups can be smaller despite the extra number.

The same parity argument proves equality of all observations. Every full choice except $F$ has a private ridge retaining a second choice. The only possible top cycle consists of $F$ with the cone on its boundary from $x$, present just on the even board. Indeed, each ridge $F-\{a_i\}$ forces its cone facet to have the same coefficient as $F$ after the private ridges are eliminated. The top Betti numbers are now one and zero.

## Lean evidence and where the proof stops

The following certificates use Lean 4.12 and its built-in library. The two main results are `GateTiming.lower` for the obstruction and `GateLink.separation` for the general family. Together they cover the combinatorial threshold and the top-cycle distinction in the specified finite model.

| Claim | Lean certificate | What is checked |
|---|---|---|
| Minimum needed to change any face | [GateTiming](../../proofs/GateTiming.lean) | If $n\le 2k+1$, even the support of the observed histograms identifies the family, assuming agreement on the empty face. |
| Matching observations and a sharp witness | [GateParity](../../proofs/GateParity.lean) | An explicit involution preserves every bin with fewer than $d$ watches. A particular bin separates at $d$. |
| Complete shortest-order records | [GateThreshold](../../proofs/GateThreshold.lean) | Constructs the full duplicate-free census, proves downward closure and applies the parity proof to the two shared fans. |
| All dimensions $d\ge3$ | [GateBoundary](../../proofs/GateBoundary.lean) | Computes the kernel over the field of two elements. The even board has only zero. The odd board also has exactly one nonzero chain. |
| The two models use the same faces | [GateLink](../../proofs/GateLink.lean) | Translates between lists of switches and paired labels in both directions, excludes larger faces and proves the joint separation statement for every $k\ge2$. |
| Exceptional lower bound | [GateFour](../../proofs/GateFour.lean) | Nine bins suffice to recover a four-number complex up to relabeling. |
| Exceptional upper bound | [GateSmall](../../proofs/GateSmall.lean) | Verifies the five-number examples, all 168 orders per board, equality of individual timing and different cycle spaces. |
| Independent seven-switch instance | [GateCycles](../../proofs/GateCycles.lean) | Checks the exact triple tables, boundary rows, absence of higher faces and unique nonbounding chain 125 + 123 + 345 + 134 + 235 + 145 on Odd. |

Run `python -B lab/check_gate.py` from the repository root. Pass `--general` for the two general statements only, or `--lean PATH` for a specific Lean executable. The [checker](../../lab/check_gate.py) combines the imported local modules in memory to avoid compiled files, then runs the individual small cases separately. Lean reports only the standard axioms of propositional extensionality, classical choice and quotient soundness for the general statements.

The certificates work with masked permutations and explicit finite boundary operators. The interpretations as physical play, passage from the mod-two top kernel with no higher faces to a homotopy obstruction, and [transfer to continuous motion](face_path_space.md) are mathematical arguments in the papers. There is no end-to-end Lean proof about manufactured parts. The [prior-work analysis](face_trade_prior.md) explains why the general counting obstruction follows independently from classical trade theory.

## Reproduction and limits

~~~console
python -B lab/face_gate.py --tight 2 0 --mode layout
python -B lab/face_gate.py --tight 2 1 --mode moves
python -B lab/face_gate.py --trade 2 0
python -B lab/test_face_trade.py --full
~~~

The [generator](../../lab/face_gate.py) accepts the observation order followed by parity 0 or 1. Its default output is a forbidden-group list with a demonstration. The [independent checks](../../lab/test_face_trade.py) replay every shortest candidate of the seven-switch example, compare compressed placement counts through $k=5$, and compute top boundary ranks through $k=6$. They also compare generated restrictions with separately defined face sets through $k=4$. The larger examples use counting identities in place of exhaustive permutations.

The full test compiles all 3,456 shortest orders from the two seven-switch puzzles into motions, then reads back and compares their visible trajectories. Both layouts use 23 bars and 29 plates. The generated lists contain 44 to 76 motions including helpers. Those lengths describe this particular lifting algorithm. They are not claimed to minimize helper travel.

The lower bound concerns this specified gate model, exact aggregated observations and one visible switch per move. High-dimensional differences need not be perceptible to a player. Timing here means ordinal position. Measuring elapsed time or watching hidden parts is a different experiment. Neither the homology calculation nor the generator validates physical manufacture.

The product trade and general universality of directed solution spaces have direct precedents. The possible contribution is the sharp switch threshold with a forced homology change, matched solution records and a guided physical construction. Priority has not been established.

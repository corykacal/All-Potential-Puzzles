# Four passes from a finite rule to a loop

A command such as reset can erase the current state. A loop in a group is reversible. Can we replace every input symbol by a **fixed** list of loops and still test rules with erasure? Yes, with four passes. In the following model this is optimal, even if a competing compiler can choose any group whatsoever.

## What counts as one pass

Choose the target group, a fixed target element and constants before seeing the input. A pass reads the entire input in either direction and substitutes a fixed group word per symbol. Passes may differ. Multiply their results in order with arbitrary fixed constants before, between and after. Accept exactly on equality to the target. Equivalently absorb its inverse into the final constant and test identity.

We count copies of the input in this expression. A Python implementation can buffer a single stream. An encoder that branches on a running state, a position-specific program or a membership test against an arbitrary subset is outside the lower bound.

**Theorem.** Four passes suffice for every regular language, using the same three generators of $V$ and the same [fixed housing](fixed_v.md) for all languages. Acceptance gives a contractible loop. Rejection gives a loop of exact order two. Three passes cannot even test whether a single symbol occurs at most twice on a unary alphabet.

## Turn a many-to-one command into swaps

Use an $n$-state total deterministic automaton. Give each state $s$ a distinct binary address $u_s$ of common length $\max(1,\lceil\log_2 n\rceil)$. Write $A_s=0u_s$ and $B_s=1u_s$. A cylinder is the set of infinite binary strings beginning with its address.

For one symbol with transition $f$, assign binary tags $t_s$ separately to the predecessors of each destination. Tags in each fiber must be prefix-free. Take a balanced complete code, including the empty tag for a singleton. Perform two layers of swaps, disjoint within each layer.

1. Exchange $A_s$ and $B_s$ for every $s$.
2. Exchange $B_s$ and $A_{f(s)}t_s$ for every $s$.

Consequently every $A_s x$ moves to $A_{f(s)}t_s x$. The new tag records the information needed to undo a merge. For transformations of this exact form, the optimal worst tag length is $\lceil\log_2 \max_j|f^{-1}(j)|\rceil$. Otherwise two predecessor cylinders must overlap in the image by prefix capacity. Permutations need no tags. A reset needs as many bits as the whole state index.

For an input $w$ concatenate commands into $T$. By induction, from start state $s_0$ we have
$$
A_{s_0}x\cdot T = A_{s_w}H_w x,
$$
where $s_w$ is the final state and $H_w$ is the concatenation of tags in reverse chronological order. This holds for every tail. It supplies a **whole cylinder** on which to read the answer.

## Reading the answer as an equation

Let $m$ swap the two children of $A_{s_0}$. Let $g$ swap $A_s$ with $B_s$ for rejecting states only. Under the right action
$$
M=T^{-1}mT,\qquad W=M g M g .
$$
The support of $M$ is precisely $A_{s_w}H_w$, where it exchanges the two children. If the state accepts, $g$ fixes that cylinder pointwise and the two involutions commute. Otherwise $g$ sends the cylinder to the disjoint spare copy. Then $W$ exchanges children in both copies, fixes everything else and has order two. The formula uses two reverse scans with inverted letters and two forward scans. It also works for the empty input.

Using the [swap compiler](fixed_v.md#one-group-diagram-on-demand), each transition costs $O(n\log(n+1))$ signed letters. The whole expression costs $O((1+|w|)n\log(n+1))$. For fixed state cylinders the $n^n$ possible maps require that much per command in the worst case up to a constant by counting words, since distinct destination maps force distinct actions. This is a cost for representing all transitions faithfully, separate from the cost of recognizing a particular language.

## Why three passes cannot suffice

Consider inputs $u v^n w$ for any fixed words $u,v,w$. Each scan contributes a fixed left factor, an $n$th power and a fixed right factor. Reverse scans merely change the factors. Pad to three scans with identities. Moving all constants rightward by conjugation gives
$$
A^n B^n C^n K .
$$
If the same target is hit at $n=0,1,2$, then $K$ equals that target, $ABC=1$ and $A^2 B^2 C^2=1$. Thus $A^2B^2=ABAB$. Cancelling left and right gives $AB=BA$. Consequently $A^n B^n C^n=1$ for every natural $n$. The argument also works along every progression $n=p+rd$ by absorbing fixed powers and replacing each base by its $d$th power, with $r$ the running index.

The language $a^0,a^1,a^2$ violates this implication at three. So does the purely periodic rule accepting all counts except those congruent to three modulo four. Both are four-state examples. The lower bound does not require any assumption on the order of a rejecting output.

[Four counters](pass_steps.md) suffice to separate all four levels. [Balanced brackets](run_stack.md) need two passes. [Counting nondeterministic runs](run_fork.md) uses a finer observation and has its own linear growth boundary.

Two extensions help separate expressiveness from computation. [Finite group kits](finite_scans.md) put a limit on testing irreversible transitions. At the other extreme [one finitely presented group](run_universal.md) gives four-scan tests for every computably enumerable language at the cost of an undecidable identity problem.

## A reproducible challenge

On the [1,168-stage housing](fixed_v.md#a-housing-with-a-decision-procedure), use the same fixed endpoints and projected travel caps for every input. A symbol specifies a sequence of based variations of the entire motion. Can the resulting loop shrink while keeping every intermediate motion legal? Try the periodic counter on four consecutive inputs. A failing challenge always contracts on the second lap.

~~~python
from lab.run_marker import compile_dfa
from lab.fixed_v import apparatus, contracts
p = apparatus()
counter = compile_dfa(4, {'a': (1, 2, 3, 0)}, 0, [0, 1, 2])
for n in range(12):
    probe = counter.probe('a'*n)
    assert contracts(p, (), probe) == (n % 4 != 3)
    assert contracts(p, (), probe*2)
~~~

Run `python -B lab/test_run_marker.py`. [Tests](../../lab/test_run_marker.py) compare 240 two-state command/input pairs to direct evaluation, check both moved copies after nonuniform merges and reset, and replay stage incidences of the finite counter. The [compiler](../../lab/run_marker.py) never runs the automaton to produce the probe.

## Prior results and proof boundary

[Golovkins, Theorem 3.1](https://arxiv.org/pdf/quant-ph/0102054#page=9) already simulates a deterministic finite automaton reversibly with predecessor tags and auxiliary states. [Bleak and Quick](https://arxiv.org/pdf/1511.02123#page=5) use conjugation of prefix transpositions. [Birget, Lemma 4.19](https://arxiv.org/pdf/1902.03852#page=33) gives a commutation test for pointwise fixers. Our result combines support transport with a single order-two rejection test and a matching scan obstruction in the stated model. Historical priority remains open.

[RunMarker.lean](../../proofs/RunMarker.lean) proves the upper construction for binary streams, including a compiler from a finite enumeration, tagged transitions, generation by finite products of prefix transpositions, and correct readout. Its example compiler uses global unary tags. The abstract fiber condition also allows the balanced codes above. [ThreePass.lean](../../proofs/ThreePass.lean) proves the matching obstruction for arbitrary groups, fixed contexts, target and scan directions. Lean does not check the quantitative implementation bounds, Python code, generator presentation or the passage to continuous motion. No physical trial has been performed.

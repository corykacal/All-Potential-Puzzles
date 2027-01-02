# Two passes for a stack

**Matched brackets of any finite number of types take exactly two passes.** The same two passes can test several stacks together. A failed test always gives a loop of order two. One of the resulting languages is already outside the context-free languages.

Use the [fixed three-generator housing](fixed_v.md) and [pass convention](run_marker.md#what-counts-as-one-pass). A letter substitutes a fixed list of based loops. Each loop varies a successful translation continuously while respecting the fixed endpoints and all travel caps. Contact, waiting and reversals are allowed. The question is whether the entire concatenation contracts to the constant family with the base motion fixed. The stack below describes the induced action of those letters on binary addresses. There is no assumption of a physical magazine with arbitrarily many parts.

## A reversible check of one-sided nesting

Pair each opening symbol with a distinct closing symbol. Neutral symbols are allowed. A valid word never closes a missing or wrong bracket and finishes with the stack empty. Thus a close followed by its open already fails, even though these symbols cancel in a free group.

Take a complete binary prefix code with one tag per bracket type and a separate bottom tag $\#$. Use $A=00$ for the live stack and $B=01$ for failure. The initial address is $A\#$. The top tag sits immediately after $A$. Every rule replaces a prefix and preserves the entire unspecified tail.

| Letter | Live rule | Failure rule |
|---|---|---|
| Open type $i$ | $A\mapsto Ai$ | $B\mapsto B1$ |
| Close type $i$ | $Ai\mapsto A$ and $At\mapsto B0t$ for every other tag $t$, including $\#$ | $B\mapsto B1$ |
| Neutral | Identity | Identity |

Here $i,t$ stand for binary tags. Within each command, sources are pairwise incomparable and targets are pairwise incomparable. The zero on first failure separates that image from previously failed stacks, which gain a one. Complete each command in Thompson's group $V$ by giving each rule a private spare prefix starting with 1. Swap sources with spares, then spares with targets. Each layer consists of disjoint transpositions.

Let $T$ be the product of the input commands, acting on the right. Induction shows that $T$ replaces $A\#$ by the address of the resulting stack or by a prefix beginning with $B$, preserving every tail. On success the entire starting cylinder returns **pointwise**. On failure its image is disjoint, either below $B$ or below $Ai$ for an unclosed top.

Take $m$ to exchange the two children of $A\#$. Output
$$
T^{-1}mT m .
$$
The [transport identity](run_marker.md#reading-the-answer-as-an-equation) makes the first three factors the child swap at the destination. On success these identical swaps cancel. On failure they have disjoint supports, giving exact order two. Unlike a general finite-state run, a valid input has removed every trace of its history. No second pair of scans is needed.

One pass is impossible even in an arbitrary group. Accepting the empty word forces the pass product to equal identity on each accepted input after cancelling the fixed constants. Accepting one matched pair then forces acceptance of the reversed pair in either scan direction.

## Several stacks with no extra scans

For a finite list of devices give each a disjoint prefix region $r$. Run its original action inside $r0$. To localize a command, replace each moved table row $u\to v$ by $r0u\to r0v$ via a temporary prefix in $r1$. The whole $r0$ region maps onto itself. No marker touches the spare region. Localize the marker directly by prepending $r0$ to its swaps. Multiply all localized commands per letter and all localized markers into one marker. Actions on disjoint regions commute, so the same two-pass test restricts on each region to the corresponding test. The loop contracts exactly when every stack succeeds.

Each failed stack contributes exactly four moved rows to the reduced prefix table. There are two child exchanges and neither can simplify since the final bits are reversed. This count is an additional computational observation of the action, as in the [run-counting test](run_fork.md).

For example let the first stack open on $a$, close on $b$ and ignore $c$. Let the second open on $b$, close on $c$ and ignore $a$. Together they test
$$
|w|_a=|w|_b=|w|_c,\qquad
|u|_a\ge|u|_b\ge|u|_c\quad\text{for every prefix }u\text{ of }w.
$$
This language is not context-free. Intersecting with the regular language $a^*b^*c^*$ gives $\{a^nb^nc^n:n\ge0\}$. The usual pumping argument on three equal blocks fails because the bounded pumping window can meet at most two blocks. Two passes are necessary here too, since the empty word and $abc$ pass but $bca$ does not.

## What an annotation buys

[Crespi Reghizzi and San Pietro, Theorem 4](https://arxiv.org/pdf/1805.04003#page=15) provide a non-erasing form of the Chomsky–Schützenberger theorem. For a fixed finite visible alphabet one can fix a bracket alphabet with neutrals, its nesting language $D$, and a letter-to-letter map $\rho$ onto visible letters. Every context-free language $L$ on that alphabet has a regular filter $R$ giving
$$
L=\rho(D\cap R).
$$
Thus one hidden choice of bracket or neutral per visible position suffices. The number of choices need not be small.

**Four passes with a fixed annotation alphabet.** Use the stack for $D$ and the [finite-state compiler](run_marker.md) for $R$ on disjoint regions. Use the four-pass test $(T^{-1}mTg)^2$, where the stack guard $g$ swaps each of $B$ and the $Ai$ with separate spare copies, fixing $A\#$. The combined marker and guard multiply the corresponding localized swaps. The resulting probe accepts exactly $D\cap R$ and still contributes four moved rows per failed component. Conversely, projecting any one such stack and regular filter yields a context-free language by closure under regular intersection and homomorphism.

**Two passes with a supplied state trace.** Allow the hidden alphabet to depend on the filter. Supply each annotated letter together with its proposed source state, then exactly one terminal annotation naming the proposed final state. This format is an external condition on certificates. In a second region use disjoint state cylinders $U_j$ and a failure cylinder $B$. For a proposed edge from $j$ to $k$, send $U_j$ to $U_k$ and every other $U_i$ to $B0U_i$. Send $B$ to $B1$. At the terminal annotation the proposed state goes to the initial state if accepting. Every other case goes to failure by the same rules. Each step extends by the two swap layers above. Start a marker in the initial state cylinder. Every honest accepting trace returns it exactly. A wrong source or terminal state sends it to failure. The first stack ignores the state indices and the terminal letter. Combining the two return tests therefore verifies a certificate in two passes, including the one-symbol certificate for an accepted empty input.

In both versions the **visible** word belongs to $L$ if some legal annotation projecting to it contracts. The [compiler](../../lab/run_stack.py) checks supplied annotations with a specified bracket alphabet and DFA. It does not infer either from a grammar or decide hidden choices by itself. For example, use openers $a,b$, closers $A,B$, and a regular filter requiring all openings before any closings. Forget case under $\rho$. The resulting visible language is exactly the even palindromes.

## Reproduce

~~~python
from lab.fixed_v import table
from lab.run_stack import compile_stack, intersect, certify

p = compile_stack({'(': ')', '[': ']'})
assert len(p.probe('([])')) == len(p.probe('([)]')) == 832
assert table(p.probe('([])')) == (('', ''),)
assert table(p.probe('([)]')) != (('', ''),)

ab = compile_stack({'a': 'b'}, neutral='c')
bc = compile_stack({'b': 'c'}, neutral='a')
assert table(intersect(ab, bc).probe('abcabc')) == (('', ''),)

proof = certify(p, 2, {a: (1, 1) for a in '()[]'}, 0, {1})
assert table(proof.probe([('(', 0), (')', 1), (1,)])) == (('', ''),)
~~~

Run **python -B lab/test_run_stack.py**. The [tests](../../lab/test_run_stack.py) compare all one-type words through length five with a direct stack, test mixed types, verify the two- and four-pass lengths, distinguish failed components and reject incorrect traces.

[Kutrib et al., proof of Theorem 5.5](https://www.numdam.org/item/10.1051/ita/2016016.pdf#page=15) already give a reversible input-driven pushdown machine for the one-type Dyck language. The present construction uses total prefix permutations, a fixed loop identity and a scan bound. The cost is linear in the annotated word length for a fixed compiled device. This result has no separate Lean verification or hands-on trial. Historical priority is unverified.

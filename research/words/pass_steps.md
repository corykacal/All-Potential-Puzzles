# Four counters separate one, two, three and four passes

Put four distinct counters on four numbered places. Each instruction is a rearrangement. **The same kit exhibits a strict hierarchy of tests requiring exactly one, two, three and four passes.** A pass replaces each letter by a fixed rearrangement, forwards or backwards through the entire word. Fixed extra moves can be inserted between passes and at either end. Success is return to the starting arrangement. Every failure in these examples returns on the second repetition of the whole test.

For the lower bounds a competing implementation may choose **any group**, an arbitrary fixed target and independent substitutions and directions per pass. A program cannot branch on the positions of the counters or select substitutions according to the letter's position. See [the scan model](run_marker.md#what-counts-as-one-pass). This restriction matters when comparing with [Barrington's permutation branching programs](https://www.sciencedirect.com/science/article/pii/0022000089900378), where the program specifies individual input queries.

## Try the four tests

Mark four slots 0, 1, 2, 3 and start each counter on its own number. An instruction such as **2013** sends the counter at 0 to 2, the one at 1 to 0, the one at 2 to 1 and leaves the one at 3 in place. A move is simultaneous. Pick up the counters in a cycle to perform it. The score counts whole scans of the word, not individual counter moves. Reset by reading all moves backwards and inverting them, or by placing each counter home.

Use a word in **a,b**. For the first challenge, find a two-letter word that passes tests one and four but fails both middle tests. Then find the shortest word that fails all four.

| Test | Instruction |
|---|---|
| 1 | Repeat **1023** once per letter. |
| 2 | Read backwards using **1023** for a and **1203** for b. Do **3210** once. Read forwards using **1023** for a and **2013** for b. Do **3210** once. |
| 3 | Scan once per instruction, in order **1203**, **3021**, **0312**. Apply that scan's instruction once per letter. |
| 4 | Do the same with **0132**, **1230**, **3120**, **3012**. |

Run `python -B lab/pass_steps.py ba` to see the commands. The first four digits after each test number give the destinations of the original counters. The [discovery search](../../lab/pass_steps.py) finds the fourth test by enumerating three permutations of order dividing four and forcing the last by success at length one. It checks length two and demands a nonidentity involution at three. Periodicity makes this finite search conclusive for a witness.

## What the tests detect

Write products as right actions, so the leftmost permutation acts first. Let $n$ be the word length.

1. The first test detects even length. Zero scans give a constant answer.
2. Let $T$ be the forward substitution in test two and $m=(0\ 3)(1\ 2)$. The test is $T^{-1}mTm$. Since $T$ fixes 3, the conjugate pairs 3 with $T(0)$. It equals $m$ exactly when that point is 0. Otherwise the product is the third nonidentity double transposition, of order two. The empty word and **ab** pass while **ba** fails. One scan accepting the empty word would force invariance under cyclic cuts, since $xy=1$ implies $yx=1$.
3. Each of the three substitutions has order three. For residues 0, 1, 2 modulo three the products are respectively **0123**, **0123**, **3210**. Two scans on $a^n$ can be written $X^n Y^n K$ by moving fixed constants to the end by conjugation. Equality to one target at zero and one implies $XY=1$, forcing equality throughout.
4. The four substitution orders divide four. The products by residue are **0123**, **0123**, **0123**, **1032**. The [three-scan obstruction](run_marker.md#why-three-passes-cannot-suffice) applies to lengths zero through three.

So **ba** solves the first challenge. For the second, failure at tests three and four requires $n\equiv 11\pmod {12}$. Eleven copies of **a** work, since an odd number of **1023** moves 0. Every shorter word fails to meet the two residue conditions together.

There is a reason test two alone uses the order of letters. On a unary alphabet two passes have the form above. If they ever hit their target at $n_0$, they hit it at $n_0+d$ exactly when $X^d=Y^{-d}$. This holds for a subgroup of integers $d$ since both sides are powers and equality is closed under adding and negating exponents. Intersect the resulting residue class with nonnegative lengths. One scan on a cyclic group suffices, allowing the infinite cyclic group for a singleton. A constant test handles the empty set. Thus strict separation at two scans needs at least two symbols.

## The minimum common group has order 24

Even with **any fixed number of scans per test** and arbitrary rejecting outputs, a single finite group realizing just tests three and four must have at least 24 elements. The four counters attain this bound in $S_4$. This statement fixes the two target languages. It concerns group order, with the upper example using the natural action of $S_4$ on four slots.

On a unary input the exponent of the group is a period of the output. The languages require this exponent to be divisible by both three and four. By Lagrange it divides the group order. Below 24 the sole candidate is therefore order 12, and some element must have order divisible by four. Take a cyclic subgroup $P$ of order four.

A Sylow subgroup $N$ of order three is normal. Indeed, otherwise there are four of them, using eight nonidentity elements. The other four elements comprise $P$, making $P$ normal. A subgroup of order three acts trivially on $P$ by conjugation because $\operatorname{Aut}(P)$ has order two. Their product would then be the entire abelian group, a contradiction. Compare [Conrad's classification of groups of order 12](https://kconrad.math.uconn.edu/blurbs/grouptheory/group12.pdf).

We have $G=NP$ and $G/N$ cyclic of order four. Every square lies in the abelian subgroup $NP^2$ since $P^2$ centralizes $N$ by the action of $P$ on a group of order three. Move all constants to the right in test four. Success at zero lets us cancel the target, leaving
$$
F(n)=X_1^n\cdots X_s^n
$$
with success exactly on identity. Since $F(1)=1$, every $F(n)$ lies in $N$ by the abelian quotient. Write each factor on odd inputs as $X_i(X_i^2)^d$ for $n=1+2d$. Move the fixed $X_i$ to the right. The conjugated squares are still squares and therefore commute. Their product at $d=1$ is $F(3)$, so
$$
F(1+2d)=F(3)^d.
$$
In particular $F(7)=1$ since $|N|=3$. But seven must fail. This rules out order 12 with no assumption about the order of a rejection.

## Two realizations and independent checks

The direct four-counter test and the [fixed housing](fixed_v.md) have the same group semantics. Use the four two-bit prefixes in lexicographic order as the slots. The first two generators already give all 24 permutations, so the third is unnecessary here. `loop` in [the checker](../../lab/pass_steps.py) uses shortest words in those two generators for individual moves. A return of all counters is equivalent to identity on the whole binary space and hence contraction of the marked loop under the housing assumptions. A prefix replacement leaves every tail untouched.

[FourSlots.lean](../../proofs/FourSlots.lean) checks the permutations, all natural lengths for the unary cases, the double-transposition test for every permutation fixing slot 3, and the orders of the exceptions. [PassSteps.lean](../../proofs/PassSteps.lean) and [ThreePass.lean](../../proofs/ThreePass.lean) check the general lower-bound implications for one through three scans, including fixed targets and contexts. The finite group size argument, unary collapse, compilation and motion interpretation are mathematical arguments outside those proofs.

Run `python -B lab/test_pass_steps.py` for the discovery check and [508 cross-checks](../../lab/test_pass_steps.py) of counter destinations, order and prefix actions through length six. No physical trial or historical priority claim is made.

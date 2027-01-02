# Two opposite scans and the words they force

Give a finite alphabet, an arbitrary group and a fixed target. In the [scan model](run_marker.md#what-counts-as-one-pass) use two scans of the entire word in **opposite** directions. Either order is allowed. A different fixed group element may be used for each letter in each scan. Fixed moves may appear before, between and after scans.

**Theorem.** A language $L$ has such a test in some group exactly when
$$
uv,\ u'v,\ u'v'\in L\quad\Longrightarrow\quad uv'\in L .
$$
All four strings being joined may be arbitrary words, including the empty word. Call this the rectangle condition. Equivalently, any two prefixes sharing a winning continuation have exactly the same winning continuations. The construction can make every rejection have exact order two.

* For regular languages, this means exactly the bideterministic languages, including the empty case by convention. One [computable housing](fixed_v.md) suffices.
* For computably enumerable languages satisfying the condition, one fixed finitely presented group suffices. Its identity problem need not be decidable.
* For finite samples, folding gives the **least** language of this kind containing the wins. This can force new wins or disprove the design, whatever group a proposed physical model uses.

## Why the rectangle is mandatory

Move fixed elements rightward by conjugation and move the final constant into the target. A reverse scan is the inverse of a forward evaluation using inverted letter images. If the reverse scan is first, $U(w)^{-1}V(w)=c$ is equivalent to $V(w)(c^{-1}U(w)c)^{-1}=c$. Thus the equation has the form $A(w)B(w)^{-1}=c$ with $A,B$ multiplicative on words. Splitting after $u$ gives
$$
A(u)^{-1}cB(u)=A(v)B(v)^{-1}.
$$
Three matching corners force the fourth by transitivity.

Use the nonempty residuals $L_u=\{v:uv\in L\}$ as states. On letter $a$ take $L_u$ to $L_{ua}$ when nonempty. This is well defined by taking a residual again. The target is unique since residuals containing the empty word overlap. Each step is a partial injection. Indeed if two states go to the same nonempty state on $a$, choose a winning continuation $v$ there. Then $av$ wins from both sources so these sources agree. Conversely, in a deterministic machine with one target and partial injective transitions a common winning continuation determines its source uniquely by going backwards. Unreachable or permanently losing states can be dropped. For the empty language use disjoint start and target with no live steps.

## The two scans suffice

Complete each letter to a permutation of an enlarged state set. Add countably many spare states in each of two regions. Send missing live sources into the first region, which maps into itself, so failure is irreversible from an ordinary start. This can be done by bijecting the first region together with the missing sources onto the first region. Biject the second region onto itself together with the missing destinations. All states can be taken countable since words are countable.

Use two identical copies of the resulting action. Let $m_q$ interchange the two copies of state $q$. If $T$ reads the word forward from start $s$ then, in right-action notation,
$$
T^{-1}m_s T m_t
$$
is identity exactly on reaching the goal $t$. Otherwise it is a product of two disjoint transpositions. This proves the abstract sufficiency.

For a finite machine, [the compiler](../../lab/opposite.py) acts directly by binary prefix replacements in Thompson's group $V$. Give states disjoint cylinders under 00 and use 01 for permanent failure. Send each legal source to its prescribed destination with no suffix changes. Divide 01 into enough subcylinders to receive every missing source and the old failure region separately. Complete by swapping all source cylinders to private spares under 1, then swapping those spares to the destinations. Each list of simultaneous swaps is disjoint. Take $m_q$ to exchange the children of a state cylinder. The word carries the initial cylinder pointwise onto the target with unchanged tails on success, or onto a cylinder disjoint from the target on failure. The same formula works. A bad run leaves exactly four moved rows in the reduced table, since the exchanged children have reversed last bits and cannot coalesce.

The [fixed motion model](fixed_v.md#a-housing-with-a-decision-procedure) turns identity into contraction of a based loop in the space of successful translations. It counts projected total travel with contact, waiting and reversals allowed. This uses the action on the **whole** starting cylinder. Merely landing in the same state with retained history need not cancel a marker, which explains why the [general finite-state method](run_marker.md) uses a guard and two more scans.

## One finitely presented group for the enumerable cases

Take all programs enumerating finite lists of positive letter indices, in parallel. Use one countable alphabet and the free group $F$ on it, so cuts inside an encoded letter need no special interpretation. For each program $e$ take two formal states $s_e,t_e$ and all their right translates by $F$. Identify
$$
s_e w f = t_e f
$$
for every printed word $w$ and every $f\in F$, taking the generated equivalence relation. The right action survives. If the printed language satisfies the rectangle condition, the permutation completion above gives an equivariant map from this quotient for $e$ to its own completed machine. Send the two formal states to its start and target. Consequently $s_e w=t_e$ holds exactly for the printed positive words. An unprinted hit would map to an actual hit.

Take one commuting involution per state of the quotient, with $F$ acting on this direct sum by shifting indices. The resulting semidirect product is recursively presented. Use one involution per formal address before identification, enumerate the required equalities, commuting pairs and shift relations. The concrete direct sum witnesses that no distinct surviving markers coincide. Embed this one countable recursively presented group into a fixed finitely presented group by [the effective Higman theorem](https://arxiv.org/pdf/1107.1489#page=3). The same two-scan formula works for every such program. Conversely equality in a finitely presented group is computably enumerable by listing consequences of relators. Together with the rectangle argument this is an exact characterization. The marker and target encode the program. A fixed [nine-reading realization](../universal/group_axes.md) follows by the general motion theorem. This is an existence construction without an effective rejection test in general.

## Direction makes a difference

Neither two-scan convention contains the other, even for regular languages. The following examples both reject with exact order two.

* **Same direction only.** Take two reflections $a,b$ of a square whose product has order four. Evaluate the word twice forward using those reflections and test identity. The empty word and each single letter pass, while $ab$ fails. This violates the rectangle condition. Every square in this group is identity or a half turn.
* **Opposite only.** Start and finish at 0 on three states. Let $x$ interchange 1 and 2, $z$ interchange 0 and 1, fixing the remaining state in each case. Let $y$ fix 0 and 1 but be undefined at 2. The empty word, $x,y,xy$ all win. Yet $zyxxz$ wins and $zxyxz$ loses. In two same-direction scans, moving constants right and using the empty win reduces the test to $A(w)B(w)=1$. The two single wins give inverse images between scans. The double win forces the images of $x,y$ to commute in both scans, whether both run forwards or backwards. Swapping these adjacent letters in any context cannot change the outcome. This contradicts the example.

## Central outputs collapse to one commuting scan

The [four-pass construction](run_universal.md) can make every output commute with the entire ambient group, even for undecidable languages. Suppose two opposite scans have this property on every input and test for identity. Move the constants to the right without changing the output $P(w)$, obtaining

$$
P(w)=A(w)B(w)^{-1}c\quad\text{or}\quad P(w)=A(w)^{-1}B(w)c
$$

with $A,B$ multiplicative. Then $c=P(\varepsilon)$ and $\delta(w)=P(w)c^{-1}$ are central. In the first case $A(w)=\delta(w)B(w)$, in the second $B(w)=A(w)\delta(w)$. In either case multiplying the equations for $u,v$ gives $\delta(uv)=\delta(u)\delta(v)$.

Thus a single scan adding the letter values in a finitely generated abelian group suffices. Exactly the languages defined by requiring this sum to equal one fixed value occur, since an abelian group itself gives the converse. Each such language is decidable by a fixed finite description of that group and the letter values, even if recovering such a description from an arbitrary ambient presentation is difficult. If each failure has order two then $c$ and every $\delta(w)$ square to one. The group they generate is a finite vector space over $\mathbb F_2$. The exact tests are systems of affine parity equations on the letter counts, including inconsistent systems.

## How much extra input buys two opposite scans?

Append a separator $\#$ outside the binary alphabet and a binary payload $f(w)$. For a language $L$ require the accepted strings to be **exactly**

$$
T_f(L)=\{w\#f(w):w\in L\}.
$$

This includes rejecting every malformed encoding. For a fixed total function $f$, the rectangle condition holds for $T_f(L)$ for **every** $L$ if and only if $f$ is injective.

Suppose two prefixes share a winning continuation. If the continuation contains $\#$, it gives the complete payload. Injectivity recovers the entire first word, and hence the prefix by right cancellation. If the continuation lacks $\#$, each prefix already includes the separator and determines its only possible winning suffix. In either case the two residuals agree. Conversely suppose $f(x)=f(y)$ for distinct $x,y$. Choose $t$ long enough that $xt,yt$ exceed both original lengths. For $L=\{x,y,xt\}$ the prefixes $x,y$ share the continuation $\#f(x)$ but only $x$ wins with $t\#f(xt)$. Thus even a finite language can expose any collision.

In particular every computably enumerable $L$ has a two-opposite-scan test of $w\#w$, with exact order two on failure. To fix even the markers, take the single computably enumerable language of all program and input pairs $p_e w$ from the [four-pass theorem](run_universal.md). Use the construction above for its duplicated strings $p_e w\#p_e w$. The same three letter commands and the same markers then work for every program. Each scan still visits the original input twice. This uses four copies of $w$ in the group expression and respects the four-pass lower bound on the original input.

**Worst-case payload length.** Even choosing $f$ after seeing $L$ cannot always improve on duplication. Take the decidable language of all even-length binary strings together with all $x1x$ for even-length $x$. For distinct strings $x,y$ of the same even length $n$, both are accepted and $x1x$ is accepted, while $y1x$ is rejected. If $f(x)=f(y)$ the preceding rectangle fails with $t=1x$. Thus the $2^n$ payloads must be distinct. There are only $2^n-1$ shorter binary strings, so some payload has length at least $n$ at each even $n$.

**Even with a promise of correct encoding**, a bounded-memory stream encoder saves at most a constant in the worst case. Suppose a deterministic machine with $K$ states reads left to right, emitting a string on each transition and optionally another string at the end depending only on its final state. For the same $L$ the pairs consisting of its final state and $f(x)$ must still be distinct across the $n$-bit strings for even $n$. Indeed an equal pair lets us cancel the common terminal output, giving identical output so far and identical state. Hence $f(xt)=f(yt)$ for every extension $t$. With $t=1x$ all four corners of the contradictory rectangle are now correctly formed. Writing $M_n$ for the maximum payload length at $n$ gives

$$
K(2^{M_n+1}-1)\ \ge\ 2^n .
$$

The promise variant needs the memory hypothesis. An unrestricted encoder could simply supply a membership bit for this decidable example.

## Inferring a rule from a few wins

Draw a fresh path for each positive example, identifying all starts and all ends. Merge endpoints of edges with the same source and letter, and merge sources of edges with the same letter and endpoint. Repeat to stability. Every map of these paths into a partial injective machine with one start and goal must respect the merges. The resulting machine itself has that form. Thus it accepts exactly the forced language. For example **ab**, **ad** and **cb** force **cd**. `infer` rejects a negative sample that has become mandatory.

This folding method belongs to the established theory of [Angluin's inference of reversible languages](https://doi.org/10.1145/322326.322334). See also [disjoint residuals, Theorem 4](https://www.uni-trier.de/fileadmin/fb4/INF/TechReports/rfsatech190210.pdf#page=10) and [Stallings folds](https://arxiv.org/abs/math/0202285). Here the application is to fixed loop substitutions, direction and the exact strength of a single marker comparison. Historical priority is open.

With a bound on input length, [the exact slot construction](../boards/delay_slots.md) completes the folded machine to finite permutations. If different states may have the same winning color, see the [per-color recurrence](../boards/delay_colors.md).

Run `python -B lab/opposite.py` and `python -B lab/test_opposite.py`. [Tests](../../lab/test_opposite.py) cover folds, conflicting data, orientation and all 32 unary sample choices through length four with seven probes per choice. [Lean](../../proofs/OppositeScans.lean) checks normalization, rectangle necessity, residuals, permutation completion and the readout **assuming** conjugation transports distinct markers. [TwoScans](../../proofs/TwoScans.lean) builds the marker group and proves the equivalence for every alphabet without that assumption. The finite-presentation embedding, V implementation and motion transfer are external. There are no hands-on trials.

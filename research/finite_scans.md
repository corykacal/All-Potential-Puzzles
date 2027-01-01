# Five counters, four scans and a limit for every finite kit

The challenge is to return five counters home when **at least one of the two letter counts is divisible by four**. Four scans suffice. No three scans work in any group. Four counters cannot do it even with arbitrarily many scans using arbitrary permutations.

This illustrates two different costs. If the finite group may change with the language, four scans capture exactly the regular languages whose minimal automata use permutations. If the group is fixed, the available tests can depend on the group's normal subgroups. We give an exact criterion for when every union of distinguishable input classes can be tested. In that case the number of scans needed in the worst case grows doubly exponentially in alphabet size.

## A hand test with two cycles

Start with one distinct counter on each of slots 0 through 4. Let $X$ move the counters around $0,2,1,3,0$ and $Y$ around $0,2,1,4,0$, each leaving its unused slot alone. Read a word in **a,b** four times.

1. Apply $X$ once per **a**.
2. Apply $Y$ once per **b**.
3. Apply the reverse of $X$ once per **a**.
4. Apply the reverse of $Y$ once per **b**.

Ignore the other letter in each scan. A win means every counter is home. To reset, undo the moves in reverse order. Try **aabbbb** and **aabbb**. The first wins. For the second the two powers fail to commute. Indeed every nonidentity power of $X$ has the unique fixed point 4, which every nonidentity power of $Y$ moves. Commuting permutations preserve each other's fixed point sets. Thus this test accepts precisely the stated language.

Use the [whole-word model](run_marker.md#what-counts-as-one-pass) throughout. Each scan reads the input forwards or backwards with its own fixed substitution of group elements for letters. Allow constants between scans and either side, and accept equality to any fixed target. Count scans even if some letters do nothing. The [three-scan obstruction](run_marker.md#why-three-passes-cannot-suffice) applies to $(aab)^n bbb$. The first three values $n=0,1,2$ win and the fourth loses.

For four counters every sixth power is in the abelian normal subgroup of $S_4$ consisting of identity and the three double transpositions. Restrict any proposed test to $a^{6i}b^{6j}$. Move the constants to the right by conjugation. The remaining powers commute and acceptance at $(0,0)$ cancels the constant against the target. Thus the test is $P^i Q^j=1$. Acceptance at $(1,0)$ and $(0,1)$ forces acceptance at $(1,1)$, which must lose. This also excludes fewer counters by adding idle slots. The [four-counter hierarchy](pass_steps.md) already used every available scan depth through four. Here a fifth counter is essential for a different four-scan rule.

## What finite scans can recognize

A reverse scan is an inverse of a forward evaluation with inverted letter images. For a finite alphabet $A$ and a finite group $G$, store the vector of **all** forward evaluations
$$
e(w)=(\phi(w))_{\phi:A\to G},\qquad E=E_G(A)=e(A^*)\le G^{G^A}.
$$
Each assignment extends multiplicatively to words. The image is a subgroup since every element of a finite group has its inverse among its positive powers. Every scan test depends only on $e(w)$. In particular no fixed finite $G$ suffices for all group languages. On one letter even an unlimited finite scan count leaves the exponent of $G$ as a period. Choose a prime not dividing that exponent and test divisibility by it.

The syntactic monoid identifies two words when every two-sided word context gives the same answer. For a language depending only on $e(w)$ this monoid is a quotient of $E$, hence a group. Equivalently the letters act by permutations on the minimal complete deterministic automaton. Indeed its transformation monoid is precisely the syntactic monoid, since states are reachable and different states are separated by some suffix.

Conversely, if that automaton uses permutations, take two copies of its states. Extend each letter to fix every point of the spare copy. Write $T$ for a forward evaluation, $m$ for the transposition of the initial point with an additional fixed point, and $g$ for the product of transpositions exchanging each rejecting state with its spare. In right-action order, $T^{-1}mT$ interchanges the current state with the additional point. Its commutator with $g$ is identity exactly on acceptance. This gives four scans in a finite permutation group. The five-counter example proves this worst case sharp.

For an individual fixed kit there is also an exact finite algorithm. Traverse the product of the given automaton with $E$ and reject the possibility if any vector occurs with both answers. Otherwise work inside $G^E$ with pointwise multiplication. Constants are constant functions and each scan is a coordinate function or its inverse. Search from identity in order of increasing cost with constants of cost zero and scans of cost one, remembering the least cost of each function. Stop at the first settled function whose identity fiber is the prescribed subset of $E$, or report impossibility after exhaustion. A final constant absorbs the target. This computes the minimum even when the answer is infinity.

## Which groups can select every subset?

Call a word a **law** of a group if all assignments of its variables give identity. Words here may include inverses. On finite groups we can replace each inverse by a positive power using a common exponent. For example, equality of the laws of $G$ and a quotient $H$ means exactly that the natural map $E_G(A)\to E_H(A)$ is injective for every finite alphabet. Equality of two evaluations is tested by their quotient word.

Say $G$ has the selection property if, for every alphabet, **every** subset of $E_G(A)$ is the accepting set of some scan test over $G$. Equivalently this asks for every language whose syntactic group satisfies all laws of $G$. Indeed the letter map to such a group factors through $E_G(A)$, and subgroups, products and quotients preserve laws.

**Criterion.** Let $G$ be finite and nontrivial. Remove its largest solvable normal subgroup $R$, writing $Q=G/R$. For each minimal nonidentity normal subgroup $M$ of $Q$ take the conjugation image
$$
H_M=Q/C_Q(M).
$$
Then $G$ has the selection property exactly when **at least one** $H_M$ has the same laws as $G$. The trivial group has only the constant accepting test, since it has no choice of a different target.

This is decidable from a multiplication table. Choose $d$ generators of $G$. A law separating a quotient from $G$ has a failing assignment in $G$. Express each assigned element by a word in the generators and substitute those words for the variables. This leaves a separating law on at most $d$ variables. So the finite evaluation groups at that many letters suffice.

Here are the group facts used below. Products of solvable normal subgroups are solvable by the extension property, giving $R$. The quotient $Q$ has no nontrivial solvable normal subgroup. Each $M$ is nonabelian, centerless and perfect since its center and derived subgroup are characteristic. The intersection of the centralizers is trivial. A nontrivial intersection would be normal and contain a minimal normal subgroup centralizing itself. Thus $Q$ embeds in the product of the $H_M$.

In $H_M$ the image of $M$ is still a copy of $M$, still minimal normal, and has trivial centralizer. Indeed if $q$ centralizes $M$ modulo $C_Q(M)$ then each commutator $qmq^{-1}m^{-1}$ for $m\in M$ lies in $M\cap C_Q(M)=1$. Every nonidentity normal subgroup of $H_M$ contains this copy, since a trivial intersection would force it to commute with $M$.

### Two obstructions

First suppose a law $u$ of $Q$ fails in $G$. Its values in $G$ lie in $R$. Replace $u$ by a commutator of two copies on disjoint variables, repeating while the new word still fails in $G$. This ends by solvability of $R$. The last failing word $v$ has pairwise commuting values, which generate an abelian normal subgroup by closure under conjugation.

Take two copies $v_1,v_2$ on disjoint letters, expanding inverses as above. The four vectors of the inputs $v_1^i v_2^j$ for $i,j\in\{0,1\}$ are distinct. To distinguish one changed bit, evaluate that block nontrivially and set the other letters to identity. A test accepting just the first three corners and rejecting the double occurrence is impossible by the same commuting argument as for four counters. This covers every nontrivial solvable group, since then $Q=1$.

Now suppose $G$ and $Q$ have the same laws but no single $H_M$ has the same laws as $G$. Choose an inclusion-minimal family of images whose product has the same laws as $G$. Such a family exists by the embedding of $Q$ above. It has at least two members. Pick two of its members. For $i=1,2$, there is a word $u_i$ that is a law of all the other members but fails in member $i$, by minimality. The two words can share the same $d$ variables by the substitution argument above. Expand inverses using the exponent of $G$. The four inputs
$$
\varepsilon,\quad u_1,\quad u_2,\quad u_1u_2
$$
give distinct vectors, since evaluation in each of the two images can detect the corresponding block independently.

Suppose a test accepts the first three corners and rejects the fourth. Write $F_{ij}$ for its output at $u_1^i u_2^j$ after multiplying by the inverse target. Regard these values as formal group words in variables for the constants and all substitutions, sharing the same variables across the corners. In each member of the chosen family at least one of the two blocks always vanishes, even in reverse scans since a reverse block is an inverse evaluation with inverted letters. Thus
$$
F_{11}F_{01}^{-1}F_{00}F_{10}^{-1}=1
$$
is a law of every member and hence of $G$. But at the actual assignment only the first factor differs from identity, a contradiction.

### Constructing selectors

Suppose $H=H_M$ has exactly the laws of $G$. Fix $x\in E$. For every $y\ne x$ some assignment to $H$ separates them. Evaluate it and multiply by the inverse of its value at $y$. This costs one scan in $H$, vanishes at $y$ and is nonidentity at $x$.

Combine two such tests by a commutator, conjugating them by constants first so their values at $x$ do not commute. Such conjugates exist. Otherwise their two normal closures would commute, though both contain the nonabelian $M$. The result vanishes wherever either input vanishes. Inverting a test is allowed by reversing the sequence of moves, inverting the constants and switching each scan's direction while inverting its letter images. Repeating gives a function supported exactly at $x$ in $H$. If $E$ has one element use a nonidentity constant.

Lift the letter images and constants arbitrarily to $G$. To remove leakage outside $x$, first work modulo $R$. Outside $x$ every output centralizes $M$ in $Q$. At $x$ it fails to centralize $M$. Take the commutator with a fixed lift of a witnessing element of $M$. The new function is valued in $R$ off $x$ and remains nontrivial in $H$ at $x$ because $M$ embeds there. Now repeatedly commute two conjugated copies, choosing the conjugators in $H$ as before and lifting them. Each repetition descends one derived subgroup of $R$ off $x$ while keeping a nonidentity image at $x$. After finitely many steps the function in $G$ is supported exactly at $x$. Multiply these functions for all rejecting vectors. Disjoint supports prevent cancellation. This proves the criterion.

For example every nonabelian finite simple group works. So does $S_5$, with $M=A_5$. A nontrivial solvable radical need not block selection. The group $A_5\times C_2$ has the same laws as its quotient $A_5$ because $C_2$ embeds in $A_5$. In contrast $A_5\times C_7$ fails by the law $x^{30}$ of $A_5$.

## One test decides the property

With any generating set of size $d$ for $G$, take an alphabet of size $d+1$. Consider the single language
$$
\{w:\text{some assignment of the letters to }G\text{ sends }w\text{ away from identity}\}.
$$
**This language has a scan test over $G$ if and only if $G$ has the selection property.**

On any one alphabet, such a test rejects just the identity vector of $E$. It can reject any chosen vector $x$ instead. Insert a fixed prefix with vector $x^{-1}$ into the input of every scan. The prefix contributes only constants, at the end for a reverse scan. Normalize the target to identity and multiply such translated tests for all rejected vectors. At most one factor is nonidentity at any input, so every subset can now be tested.

Both obstructions fit on $d+1$ letters. The second already fits on $d$. For the first, compress the last failing word $v$ to a word $w$ on $d$ variables by substituting generator words. Its values still lie in the same abelian normal subgroup. Choose an assignment witnessing failure, then set the variables to identity one at a time until the value first changes. For that variable $z$ the word
$$
w\,\bigl(w|_{z=1}\bigr)^{-1}
$$
still fails somewhere and always vanishes when $z=1$. Make a second copy changing only $z$ to a fresh variable. Setting either switch variable to identity leaves the other copy free to fail. The four corners remain distinct and the commuting argument still applies. This proves the assertion. In particular a group of order $g$ needs at most $1+\lfloor\log_2 g\rfloor$ letters for this decision, since adjoining a generator outside the subgroup so far at least doubles its size.

The extra letter can matter. With $G=C_2$ a single unary scan distinguishes odd length and thus tests the language above on one letter. On two letters no test over $C_2$ can distinguish the identity vector from all three other parity vectors. Every such test factors through one linear form over the two-element field.

## How many scans can a fixed kit need?

Fix a group satisfying the criterion. Let $m=|A|\ge1$, $D=|E|$, and let $s$ be the maximum of the minimum scan counts over all subsets. Moving constants right by conjugation leaves at most $2|G|^m$ choices per scan and one final constant. Pad shorter tests with idle scans. Counting all subsets gives
$$
\frac{D-\log_2 |G|}{1+m\log_2 |G|}\le s
\le O_G\bigl(D(\log_2 D)^2\bigr).
$$
For the upper bound choose at most $\log_2 D$ coordinates in $H$ separating all vectors. Start with the full group $E$ and keep intersecting kernels of coordinates nontrivial on the current intersection. Each step at least halves the size and all kernels intersect trivially. For one $x$, use one single-scan test per chosen coordinate and per wrong value in $H$. Combine in a balanced commutator tree. Padding to a power of two with nonidentity constants, each level multiplies the maximum scan cost by at most four, giving quadratic cost in the number of leaves. Lifting adds a factor depending only on $G$.

There is also an explicit growing challenge. Let $s_0$ count the minimum scans for the language above rejecting just the identity vector on $m$ letters. This time one selector suffices. Conversely the forward evaluation homomorphisms underlying the chosen scans must have trivial common kernel on $E$. Otherwise a nonidentity vector gives exactly the same scan outputs as the empty word. The induced injection into $G^{s_0}$ gives
$$
\log_{|G|}D\le s_0\le O_G\bigl((\log_2 D)^2\bigr).
$$

In fact
$$
2^{2^m-1}\le D\le |G|^{|G|^m}.
$$
The upper bound counts vectors. For every nonempty subset of letters make a nested commutator using each once, taking the letter itself for a singleton. It vanishes if any of those letters is identity, yet can be made nontrivial since a nonabelian minimal normal subgroup of $Q$ is perfect. More explicitly, start with a nonidentity element of $M$ and choose each next element of $M$ not commuting with the current value, using its trivial center. Lift to $G$. Form products of any subfamily of the resulting words in fixed order. Two different choices differ on an inclusion-minimal subset where the choices disagree. Set all letters outside that subset to identity and realize a nontrivial value on it. All other surviving factors agree and cancel on comparison. This proves the lower bound. Thus $s$ grows doubly exponentially in $m$ even for a fixed five-counter kit.

## Sources and checks

[Maurer and Rhodes (1965)](https://doi.org/10.2307/2034697) prove full polynomial function representation for finite nonabelian simple groups. [Kovács and Newman](https://archives.maths.anu.edu.au/people/Kovacs/K015.pdf) study critical finite groups, monoliths and group varieties. [Barrington](https://www.sciencedirect.com/science/article/pii/0022000089900378) uses bounded-width permutation programs with individual input queries. Here each variable read is an evaluation of the whole word. Only the identity fiber matters. The quotient criterion, its two obstructions and the counts above are mathematical arguments. Historical priority is open.

The check below uses simultaneous moves and tests all residue pairs. It also enumerates the sixth powers that obstruct any four-counter solution.

~~~python
from itertools import permutations, product

def mul(p, q):
    return tuple(q[i] for i in p)

def power(p, k):
    q = tuple(range(len(p)))
    for _ in range(k):
        q = mul(q, p)
    return q

x, y = (2,3,1,0,4), (2,4,1,3,0)
for i,j in product(range(4), repeat=2):
    p, q = power(x,i), power(y,j)
    result = mul(mul(p,q), mul(power(p,3),power(q,3)))
    assert (result == tuple(range(5))) == (i == 0 or j == 0)
v = {power(p,6) for p in permutations(range(4))}
assert len(v) == 4 and all(mul(p,q) == mul(q,p) for p,q in product(v, repeat=2))
~~~

No Lean verification or hands-on trials are claimed.

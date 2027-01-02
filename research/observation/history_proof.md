# A 135-beat puzzle proof with one bit of winding memory

**Research result.** In the discrete three-track Crescent mission, the minimum length of a walk that visits the checkpoint, reaches the exit for the first time and has zero signed winding is **135**. The standalone [Lean proof](../../proofs/History.lean) checks a full legal witness and a matching lower bound for walks of arbitrary length. It also proves a stronger result about the equality cases. There is no assumed cut-off on the winding counter.

The surprise is that retaining winding parity alone admits a 91-beat false solution, yet the checker can establish the exact optimum with parity as its only winding memory. The checker combines this bit with two price changes on individual moves. Their effect telescopes away on every qualifying walk.

## General theorem for a signed history constraint

Let a system have states S, a directed step relation, a start state and an integer increment $w(p,q)$ per step. Different moves between identical endpoints must have the same increment in this formulation. If necessary, retain the move label in the state. A trace to p has length n and history $W=\sum w$. Its length is the number of steps, including any whose increment is zero.

Fix an integer price $\lambda$. Assign an integer label $d(p,b)$ to each state and each possible parity bit b. Require on every step and both bits

$$
d(p,b)\ \le\ 1+\lambda w(p,q)+
d(q,b\mathbin{\mathrm{xor}}\operatorname{odd}(w(p,q))).
$$

**Lemma 1.** Every trace from s to p satisfies

$$
d(s,0)-d(p,\operatorname{odd}(W))\le n+\lambda W .
$$

The empty trace gives equality. Extending by one move uses the local inequality with the previous trace's parity. Integer parity composes by exclusive-or, including for negative increments. Distributivity gives the new total price. This proof works for infinite state sets and negative adjusted costs whenever such labels exist. These are the declarations `History.odd_add` and `History.telescope`.

Suppose two label systems at prices $\lambda-1$ and $\lambda+1$ each give a lower bound K on the corresponding adjusted costs for all accepted even-history traces. Their individual labels need not coincide.

**Lemma 2.** The middle price satisfies

$$
n+\lambda W\ \ge\ K+|W|.
$$

Indeed, the two neighboring bounds imply $n+\lambda W\ge K+W$ and $n+\lambda W\ge K-W$. Equality with K at the middle price forces $W=0$ and $n=K$. Conversely a length-K walk with $W=0$ gives equality. `History.sandwich` formalizes the central bound and the tightness implication. The absolute-value inequality is a direct consequence of the same two hypotheses.

This is a sufficient certificate, with no general assertion that every puzzle admits suitable neighboring prices. A negative cycle on a route to acceptance can destroy the lower bound. One can change the prices, keep more history or fall back to the grammar method in [Interaction search](../tracks/interaction_search.md).

## The exact finite model checked by Lean

The proof includes the full level lists, expanded below as digits. Each column position is a zero-based local index. Repeated heights are different positions.

| Track | Heights from start to finish | Last index |
| --- | --- | ---: |
| A | 01234321234321234345 | 19 |
| B | 012323232345 | 11 |
| C | 01232123432123212345 | 19 |

Start at $(0,0,0)$ with the seen bit false. In a step, each track independently moves one index forward or backward within its list. Keep triples at a common height. Consecutive heights on every list differ by one, so the height change is shared. The exit $(19,11,19)$ has no outgoing edges. On arrival at $(11,9,3)$ set the seen bit permanently. The accepting endpoint is the exit with that bit true.

For a triple p let $x(p)$ indicate a C index in $[7,9]$, and let $y(p)$ indicate an A index in $[5,7]\cup[10,13]$. Use the signed edge increment

$$
w(p,q)=(1-y(p))(x(q)-x(p)).
$$

The condition $W=0$ is part of the formal statement. The separate [square-winding argument](../tracks/dial_transfer.md) explains why it tests cancellation for this marking. In particular, x and y cannot change together here. For a different event alphabet or simultaneous changes one must justify the reduction again.

### Numerical certificates and local checks

Both multipliers are small integers. The label for the unseen, even start is 335 under each price. The seen, even exit has label 200. Their difference gives K = 135. The common offset of 200 keeps the stored digits positive.

There are 282 equal-height triples, including isolated ones. The proof file packs eight three-digit labels per triple into a natural number. From the least significant group upward, the first four are for price 25 and the next four for price 23. Within each group the order is unseen-even, unseen-odd, seen-even, seen-odd. The A index chooses a row and the ranks of B and C among indices at the same height select the entry within that row.

The ranks and numbers determine only the candidate potential. They cannot change the step relation. In particular a lookup error cannot remove a legal edge from the check. The checker iterates all $20\times12\times20$ index triples, testing equal-height sources, generating every adjacent legal target and checking both values of both flags at each price. Distinct out-of-bounds sentinel heights keep an invalid index from passing the equality test. By construction no transition leaves the exit. The checker includes the otherwise unreachable combinations of the checkpoint position with an unset seen bit.

The soundness theorem converts a successful Boolean check into the local inequalities for every declared edge. The two concrete checks are reduced in Lean. They require neither the shortest-path algorithm used to find labels nor a solver installation. The resulting bounds are

$$
135\le n+23W,\qquad 135\le n+25W
$$

for every seen first exit of even winding. A qualifying walk has $W=0$, so it needs at least 135 beats. For any even-winding walk with $n+24W=135$, Lemma 2 also gives $W=0$. The converse is immediate.

### The upper bound and what counts as a sighting

The proof stores the [135 individual step digits](../background/verification.md) directly. Each digit encodes one sign for each track. For example, digit 1 decrements A and B and increments C. The replay checks the declared step relation at every move, accumulates the integer winding and verifies the accepting endpoint, length and final winding. Induction on the witness turns this calculation into an existence proof.

Beat 75 is the checkpoint. In the proposed disc version the player must additionally turn to headings $(9,16,2)$ while still there. That adjustment is permitted at zero beat cost in the abstract sighting rule. If the sighting is optional and free at this triple, automatically crediting it cannot discard any successful walk. To justify a real prototype one must still show that no other reachable pose can produce a valid sighting and that the intended pose works with the actual clearances.

## Checking and scope

Run `lean -j1 proofs/History.lean` from the repository root. The file uses the Lean prelude mode and imports Init only. It was checked with Lean 4.12.0. All numeric certificates are embedded. No external computation is admitted as a theorem, no custom axioms are declared and the proof uses no native evaluation tactic. Standard Lean dependencies can be inspected using `#print axioms` on the named results.

| Lean name in the History.Crescent namespace | Claim |
| --- | --- |
| sound | A successful local table check suffices for every legal edge and parity |
| support | Both signed lower bounds hold for any seen exit of even winding |
| rigidity | Tightness at price 24 forces zero winding and 135 steps |
| upper | A concrete valid walk of 135 steps with zero winding exists |
| exact_minimum | That witness and the lower bound establish the optimum |
| tight_iff | At a seen exit of even winding, price-24 cost 135 is equivalent to zero winding and length 135 |

The separate [verification experiment](../background/verification.md) counted 2,304 optimal index walks on the graph of tight edges. The Lean equivalence justifies using the middle price to recognize those walks. The graph count itself, the physical geometry, the optical reader and actual print quality are outside this formalization.

## Relationship to earlier methods

[Handler and Zang](https://onlinelibrary.wiley.com/doi/10.1002/net.3230100403) study Lagrangian bounds for constrained shortest paths. [McConnell and colleagues](https://people.mpi-inf.mpg.de/~mehlhorn/ftp/CertifyingAlgorithms.pdf) describe the separation between producing answers and checking their witnesses. The project-specific result here combines a parity state with two signed additive potentials and a checked replay for the concrete track lists. No priority claim is made about the general technique.

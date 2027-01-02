# When a discrete solution certifies a physical optimum

**Claim.** A single route can certify an exact optimum even when some physical poses mapped to the same station cannot reach one another. Use a small graph to certify the chosen route and a second, more permissive graph to exclude cheaper solutions. The two proofs can use different state descriptions. This matters when rotating, lining up a key, or withdrawing a released pin takes motion but earns no points.

The finite-trace argument builds on [Lynch and Vaandrager's forward simulations, §3.2](https://pure.uva.nl/ws/files/977588/1153_12073y.pdf) and the use of [cost-preserving abstractions in planning](https://bonetblai.github.io/reports/ICAPS17-abstractions.pdf#page=2). The contribution here is a puzzle-specific certificate combining directed connectors, terminal adjustments, ordered observations and separate models for the two bounds. No claim of historical priority is intended.

## 1. Event model

A system has states, quiet transitions and transitions emitting one event from an alphabet $E$. A finite run has a trace $t\in E^*$ obtained by dropping the quiet transitions. Write $x\Rightarrow^t y$ for such a run, allowing the empty run. A goal predicate $G(y,t)$ can inspect both the final state and the trace. Let $\mathcal W(x)$ be the set of traces of winning runs from $x$.

An observed event can be **free**. For instance, a checkpoint sighting may change the goal test while costing zero crossings. Record it explicitly. Only actions that leave no event in the record are quiet. Any information needed to govern future motion must remain in the state. An exit that stops play must have no further playable transitions.

## 2. Local test and theorem

A relation $R$ transfers system $A$ to system $B$ if every related pair $a\,R\,x$ satisfies three conditions.

1. Each quiet step $a\to b$ can be matched by $x\Rightarrow^\epsilon y$ with $b\,R\,y$.
2. Each event step $a\xrightarrow{e}b$ can be matched by $x\Rightarrow^{[e]}y$ with $b\,R\,y$.
3. If $G_A(a,t)$ holds, there is a final adjustment $x\Rightarrow^\epsilon y$ with $G_B(y,t)$.

**Lemma.** Transfer implies $\mathcal W_A(a)\subseteq\mathcal W_B(x)$. Transfer relations compose.

**Proof.** Induct on the finite source run. Concatenate each matching segment with the run obtained for the remaining steps. At the end use condition 3, which preserves the trace. To compose two transfers, match each first-stage segment through the second transfer by the same induction. For a finish, transfer the first final adjustment and append the second. ∎

Use a route graph $A$, the physical model $B$, and a graph $C$ covering every possible physical solution. Fix starts $a,x,z$. Suppose $R$ transfers $A$ to $B$, $Q$ transfers $B$ to $C$, and $a\,R\,x$, $x\,Q\,z$. Then

$$
\mathcal W_A(a)\subseteq\mathcal W_B(x)\subseteq\mathcal W_C(z).
$$

**Theorem.** For any common score $c:E^*\to\mathbb N$, if $t\in\mathcal W_A(a)$ and every $s\in\mathcal W_C(z)$ satisfies $c(s)\ge c(t)$, the physical minimum is exactly $c(t)$. The same event trace wins optimally from **every** physical start satisfying both relations.

**Proof.** The first inclusion supplies the witness. The second gives the lower bound for every possible competitor. Repeat for each related start. The quiet motions realizing $t$ may depend on that start. ∎

For additive scores, assign price $p(e)\ge0$ and certify a natural-valued potential $d$ on $C$. Check $d(i)\le d(j)$ on quiet steps, $d(i)\le p(e)+d(j)$ on event steps and $d=0$ at every accepting endpoint. Summation gives a lower bound of $d(z)$. Equality with the lifted route's cost suffices. History-dependent lower bounds may require extra state in $C$.

## 3. How little geometry needs to be certified?

For the upper bound let $A$ be just a chain of positions along a winning route, with no quiet edges. Repeated visits to a station can have distinct chain indices. Let $R(a)$ consist of the physical landing poses covered at that visit. For each $x\in R(a)$ and chosen edge $a\xrightarrow e b$, supply

$$
x\Rightarrow^\epsilon u \xrightarrow e v \Rightarrow^\epsilon y,\qquad y\in R(b).
$$

The final landing must also permit the required finish. The connectors are directed. There is no obligation to connect every pose in a whole station. For the lower bound a station map $f$ suffices when every quiet motion preserves $f$, every physical event projects to the matching edge of $C$, and every physical win is accepted in $C$. This obligation includes off-route motion.

**Failure test.** Suppose event $a$ reaches the left pocket of a station and event $b$ departs its right pocket. Both projected edges exist. With no left-to-right connector the abstract word $ab$ cannot be played. A right-to-left connector alone changes nothing. A left-to-right connector repairs the lift. Adding a one-event bypass to the finish then invalidates a two-event lower bound unless the bypass is excluded by the physical rules.

**Application.** For the [synchronized dials](../tracks/dial_transfer.md), use exact-radius landings on the chosen spokes. Rotation to a departure spoke is quiet. Completing a radial strip emits the ordered spoke crossing. Partial entries that retreat through the entry flank stay quiet. The final outward slide after release belongs to condition 3. To make the station map unambiguous during a partial entry, remember the last completed crossing or the entry flank. The strip separation argument must cover every allowed motion. With those hypotheses and the [discrete route and lower bound](../tracks/interaction_search.md), the 57-crossing escape transfers. The 135-crossing combined mission additionally needs correct checkpoint and word observations in both directions.

## 4. Verification boundary

[The Lean source](../../proofs/Lifting.lean) checks the finite-run lemma, composition, the two local geometric interfaces, exact optimality, uniformity over starts and the additive potential certificate. The principal results are `Transfer.run`, `Transfer.wins`, `Transfer.compose`, `ports`, `projection`, `exact_between`, `uniform_minimum` and `exact_by_potential`. The file uses only Lean core and was checked with Lean 4.12.0.

This formalization assumes the transition relations. To apply it, prove that each legal successful physical trajectory decomposes into finitely many such segments and that the proposed connectors are actually traversable. Infinite chattering, unclear observations, flex, tolerances and escape by lifting demand separate analysis. The theorem establishes existence for each covered start. It does not give a player who cannot distinguish those starts a common control policy, or preserve the number of physical trajectories realizing a trace.

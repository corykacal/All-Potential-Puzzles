# Which changes of width preserve an experiment?

[Lean source](../../proofs/Probes.lean) · [Cost and experiment paper](../background/stretch.md)

A designer may shorten a channel from ten steps to two while lengthening a different one. Which measurements survive? The relevant threshold is whether there is room to enter a channel and come back before reaching its other end.

## A simultaneous transport theorem

Fix an alphabet of departures $L$. A device has an arbitrary station set $S$ and a labeled relation $R\subseteq S\times L\times S$. A label $\ell$ has the same positive integer width $w_\ell$ in every device. Each departure nondeterministically selects one compatible edge. Once inside, the player can change direction freely but must keep that edge until reaching an endpoint. Only stations are terminal.

At a station the recorded command is **enter** with its label. Inside it is **away** from the original departure or **back** toward it. A record $t$ determines a binary relation $F_{R,w}(t)$ on stations, containing exactly the pairs joined by a run of that record. An empty relation is allowed.

**Theorem** (`transport`). Let $W(w)=\{\ell:w_\ell>1\}$. Suppose $W(w)\subseteq W(v)$ and some guide permits a run of $t$ between stations at widths $w$. There is one record $s$ such that

$$
\forall S,R,\qquad F_{R,w}(t)=F_{R,v}(s).
$$

The order matters. The same $s$ works for all starts, goals and competitors, including those with no remaining runs. The Lean statement uses pointwise logical equivalence of membership and quantifies over station types in a common universe. It requires neither finiteness nor determinism. A guide may be a reference mechanism, or a separate device enforcing the legal height range when all competitors might fail.

## What Lean verifies

1. **Fine motion.** `Run` stores both endpoints and two counters at an interior position. At offset $k$ from departure they equal $k-1$ and $w_\ell-k-1$. A command moves one step. The parameter `extra` is $w_\ell-1$, so `doubled` is constantly one.
2. **Normalization.** `normalize` inducts on the guide run. It erases moves between interior points, keeps entry and the final exit, and expands a one-step crossing to entry followed by away. Every pair is now a doubled crossing or a doubled probe. `Ready` certifies that probes occur only where the source width exceeded one. The induction compares runs with aligned counters but unrelated chosen vertices. This gives both directions for every terminal pair, preventing new false successes on a competitor.
3. **Expansion.** `cross_iff` identifies a monotone crossing with the old edge relation. `probe_iff` identifies an immediate return with identity restricted to stations having a suitable outgoing edge. `reproduce` expands each crossing at destination width and each licensed probe in two steps. Composing the equivalences proves `transport`.
4. **Observation.** `observation_transfer` applies the theorem to any test invariant under pointwise equivalence of all terminal relations. A test may combine successes and failures. `observation_region` proves feasibility invariant when the sets of widened labels coincide. `observation_all` proves feasibility at some width vector equivalent to feasibility at all-doubled widths.
5. **Language comparison.** `inclusion_all` and `equality_all` prove that inclusion or equality of successful records at every width vector is equivalent to the corresponding comparison at all-doubled widths. A successful source run supplies the guide. This compares the two devices within each layout. A particular successful record can change length between layouts.

## Handwritten bridge to ordinary up and down commands

For the leveled graphs in [the paper](../background/stretch.md), label departures by **old level and direction**. Give the two orientations of each band its common width. Begin at a common known station height. The cumulative height of a raw word is determined even if a particular candidate dies. At each old station height the next sign specifies the departure label. Until the next station height, matching that sign means away and opposing it means back. This gives one tagging for all candidates. Conversely, erase a legal tagging by decoding the departure sign and its relative interior steps. Fresh, unbranched edge interiors ensure that neither operation changes the possible station endpoints. A guide moving on the chain of old levels suffices to enforce legal height records.

The parser argument uses the common height convention and tied widths for the two orientations. The doubled layout itself satisfies those ties. The proof file starts with tagged runs. The parser, graph subdivision construction, finite observer algorithm, weighted minima and physical sensor behavior remain outside this check.

## Why the threshold matters

Consider the undirected graph with two bottom stations $a,c$ sharing one upper neighbor and an isolated bottom station $e$. At width two, up then down produces exactly the pairs $(a,a),(c,c)$ on the bottom stations. At width one the empty word also preserves $e$, while every nonempty legal return allows switching between $a$ and $c$. Other records give no bottom-to-bottom pairs. No width-one word reproduces that relation. This handwritten example shows why the general transport guarantee needs a probe condition. It does not assert that a particular pair of puzzle stacks becomes distinguishable after stretching.

# Exact directed records on a reversible board

[Lean certificate](../../proofs/Layers.lean) · [Board construction and prior work](../universal/realization.md#7-directed-puzzles-using-a-symmetric-price) · [Prices optimized for one graph](../travel/price_limits.md)

A reversible board can enforce directed solutions through the score. For every positive horizon $H$ and nonnegative integer edge bound $W$, the **least uniform base price** for the construction below is

$$
K_*=\lfloor HW/2\rfloor+1.
$$

At or above this threshold the board preserves every first-hit edge record up to the horizon. At every smaller nonnegative integer base there is a four-state graph for which the board changes even the answer to “can I finish?”

## What counts as a record

A directed input has separate types for states and edge identities. An edge has one source, one destination and a nonnegative integer weight. A directed record begins at the chosen start and stops on first reaching any goal. The empty record qualifies when the start is a goal. Only edges out of non-goals need a weight bound.

Make copies of every state at levels $0,\ldots,H$. For every non-goal edge $e:u\to v$ put a row from $(u,j)$ to $(v,j+1)$ at each $j<H$. For a goal $g$ install just the padding row $(g,j)$ to $(g,j+1)$ in the forward direction. Both kinds of rows are physically reversible. Their names retain the lower level and either the edge identity or the padding station. A traversal records this name and its direction. Arrival at a goal on the top level ends play.

Every completed row costs $K+w_e$ in either direction. A padding traversal costs $K$. Accept only finished records of total price at most $H(K+W)$. This convention includes every completed backward traversal. An excursion returning to the same port without crossing a row emits no record.

## The checked correspondence

Fix a start and original cost $c$. The Lean declarations `toBoard` and `toDirected` map between the following sets.

| Input records | Board records |
|---|---|
| First-hit edge lists of length at most $H$ and cost exactly $c$ | Qualifying row lists of price exactly $HK+c$ |

**`bijection`** proves the two maps inverse whenever $HW<2K$. **`standard`** instantiates $K_*$. The proof works with arbitrary state and edge types. Finite fabrication requires a finite instance.

1. **Lift.** Encode the directed edges on consecutive layers, then append exactly enough padding at the reached goal. Each of the $H$ rows contributes $K$. Only original edges add weight. `lift` proves qualification and the exact price shift.
2. **Exclude reversals.** A finished board walk from layer zero with $b$ backward traversals has $H+2b$ rows (`balance`). Its price is at least $(H+2b)K$. If $b>0$, the strict gap forces this above the cap (`no_reverse`).
3. **Recover.** On a forward walk, arriving at a goal leaves only the padding choice. `project` proves that erasing padding gives a first-hit record and encoding it reconstructs every row. `recover` adds the exact price. `unique_padding` shows that two qualifying walks decoding to the same edge list are identical.

The maps preserve the whole cost histogram for finite instances. Parallel edges remain separate choices even when they carry equal labels. Compare [counting by visible word](../travel/counts_lean.md), where several choices may contribute to the same count.

## Why the strict inequality matters

Use the three zero-cost arcs $S\to P$, $Q\to P$ and $Q\to G$, with goal $G$. A loop at $Q$ of weight $W$ attains the bound. Every directed attempt from $S$ gets stuck at $P$. The board allows

$$
S_0\to P_1\to Q_0\to G_1,
$$

then $H-1$ padding rows. The middle step goes backward. Its full price is $(H+2)K$, which passes the cap exactly when $2K\le HW$.

`Obstruction.false_positive` checks this walk and directed impossibility for every positive horizon. `sharp` handles every smaller base. `universal` proves the threshold necessary and sufficient for solvability agreement on all input graphs. The negative example is finite, so restricting the class to finite graphs leaves the threshold unchanged. At horizon zero there is no row and the sharpness claim does not apply.

## Scope

[Prices.lean](../../proofs/Prices.lean) studies potentials on directed networks. Here the potential is simply $jK$ at layer $j$, and the accepted input bound is $HW$. The specialized proof constructs the layers and handles multiple goals, early arrival and padding directly. The two files check independently.

The certificate concerns identified, scored row records. It does not prove the geometry of the decks, prevent physical reversals, establish that a player can see all costs, or count continuous hand motions. Replacing each priced row with unit segments can create additional recorded detours. Choosing a finite horizon that preserves an unbounded mission is also a separate argument.

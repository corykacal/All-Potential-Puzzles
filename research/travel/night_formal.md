# Can a computer check every Night Line price?

**Yes. For every permission table, every list of row prices and every legal script, [Lean](../../proofs/NightLine.lean) now checks that no solution is cheaper than the published formula and that one of exactly that price exists.** The recurrences for two keys, for any fixed number of keys and for any table of permitted pairs follow for boards of every size. Two more files check the [largest edit between shortest solutions](night_gap.md) and the full list of rules that need it. The proofs use Lean 4.12 core with no library, no native evaluation and no axioms beyond the three standard ones.

We also worked through the older hand proofs line by line. We found no gap. The places that needed extra words are listed below.

## Try the smallest interesting case

Use three rows with left, center and right stops and two washers. A counter in the center holds a washer and needs a right counter directly above it, except on row 1. Start with every counter left. Bring row 3 right and leave rows 1 and 2 left. With one washer the best is 14 clicks. Can you do it in twelve with two?

**Solution.** Positive numbers move a row right, negative ones left.

~~~
+1 +1 +2 +2 -1 +3 +3 +1 -2 -2 -1 -1
~~~

Both washers are in use while row 3 passes the center. The theorem says that eleven clicks never suffice. It says the same about 316 clicks on ten rows with two washers, 338 on twelve rows with three, and the 52 clicks of the [six locks](night_law.md#six-locks), all without listing positions.

## Prices

A **board** is a list of letters L, C and R. It is legal if every C except in row 1 has R directly above it, and if in the list of R's every run of supporting ones after a non-supporting one has even length. A **rule** is any condition on the set of centered rows that allows each single row and passes to subsets. A move takes one counter to a neighboring stop. Row $i$ charges a fixed natural number $c_i\ge0$ in both directions. Every board on the way must be legal and allowed.

For a set $A$ of rows, $X_A$ is the board with $A$ centered, its supports right and all else left. $Y_B$ is $X_B$ with the last row right. Numbers $D_m$, $P_m$ and $a_m$ satisfy the **law** if $D_0=0$ and

$$
D_m=2(c_m+D_{m-1}-P_m),\qquad a_m=D_m-D_{m-1}-c_m,
$$

where $P_m$ is the largest sum of row values $a_i$ over sets in rows $1,\ldots,m-2$ that are allowed together with row $m$.

**Theorem.** Every rule and price list has exactly one such law. The least price from $X_A$ to $Y_B$ on $m$ rows is $D_m-\sum_{i\in A}a_i-\sum_{i\in B}a_i$. In particular the challenge from all left to only the last row right costs $D_m$.

| Lean name in `NightLine` | Claim |
|---|---|
| `law_exists`, `law_unique` | The law has exactly one solution for each rule and price list |
| `upper` | The construction reaches the price, by a legal and allowed script |
| `lower` | Every legal and allowed script costs at least as much |
| `exact`, `challenge` | The two together, for all transfers and for the home challenge |
| `law_grow`, `gain_pos` | $D_m$ and the row values never decrease |
| `keys_exact`, `bill_eq` | With $k$ interchangeable keys the least price is $D_m=D_{m-1}+2D_{m-2k}+2(c_{m-2k+1}+\cdots+c_m)$, where a term with a negative index is dropped |
| `two_keys_unit`, `three_keys_unit` | At unit prices $D_m=D_{m-1}+2D_{m-4}+8$ for two keys and $D_m=D_{m-1}+2D_{m-6}+12$ for three |
| `pairs_peak`, `two_keys` | For two keys and any table of pairs, the latest compatible row always wins, which gives the exact price by a short recursion |
| `two_keys_ten`, `three_keys_twelve`, `six_locks`, `six_locks_alternating` | The values 316, 338, 52 and 92 |
| `legal_eq` | The scanner used in the proof equals the run rule in words |

## How the lower bound works

The construction is the one in the notes. To cross row $m$, park a best set above it, click row $m$ twice and undo the parking in the new order. The lower bound needs one idea for scripts of arbitrary shape. Read the script backwards and carry the least bill that is still to be paid.

Let the goal be $Y_B$ on $m$ rows. By induction suppose the bound holds on fewer rows. Each board $s$ on the way gets a claim about the price $w$ of the rest of the script.

* **Row $m$ is left.** The rest must contain a walk of the upper rows from their present place to some $Y_T$ with $T$ allowed beside $m$. It costs $v$, and $w\ge v+2c_m+D_{m-1}-a(T)-a(B)$.
* **Row $m$ is right.** Either the same claim holds, or the upper rows simply walk to $X_B$ at a price of at most $w$.
* **Row $m$ is centered.** Let $s'$ be the board above its support. If $s'$ is parked as $X_T$ then $w\ge c_m+D_{m-1}-a(B)-a(T)$. In general rows below the next center $i$ are left and $w\ge c_m+D_{m-1}-a(B)-a_i-a(T)+v$, where $v$ is the price of a walk of rows $1,\ldots,i-2$ to some $X_T$.

The claim holds at the goal. It survives each click read backwards. A click above the last row only lengthens the walk inside the claim. While row $m$ is centered, the rows between its support and the next center are frozen, so the only clicks are those of row 1 or of the rows above the next support. This is `hold_move`. When row $m$ enters or leaves the center, the board above it is legal under both parities, so it is some $Y_T$. This is `regular`. Two such sets differ in value by at most the price of a walk between them. This is `vary`, a consequence of the construction and the bound on fewer rows. At the start the claim is the theorem. ∎

The published proof cuts a script at visits of row $m$ and compares the pieces. The backward version needs no cuts and treats zero prices without extra work.

## The largest edit

[NightGap](../../proofs/NightGap.lean) and [NightReach](../../proofs/NightReach.lean) treat scripts as words of clicks at unit price. An edit replaces at most $k$ consecutive clicks by equally many others. `Link k S u v` says that such edits lead from $u$ to $v$ inside the set $S$. `Width F n w` says that $w$ is the least number for which edits of at most $w$ clicks connect all shortest scripts.

| Lean name | Claim |
|---|---|
| `NightGap.Up.skip_cases`, `NightGap.Up.park_cases`, `NightGap.shape` | The exact form of every shortest script, including everything that can happen while the last row is held |
| `NightGap.lag`, `NightGap.tie` | The two lemmas on scripts with a common start |
| `NightGap.joined`, `NightGap.widest` | Edits of at most $\max(2,2^{m-3})$ clicks connect all shortest transfers on $m$ rows, for every rule |
| `NightGap.six`, `NightGap.four` | Two clicks suffice through six rows, and there is one script through four rows |
| `NightReach.width_exact` | The largest width is $0$ for $n\le4$, $2$ for $n=5,6$ and $2^{n-3}$ from seven rows on, reached with at most three centers |
| `NightReach.width_iff` | The width is $2^{n-3}$ exactly under the [three conditions](night_gap.md#the-theorem) |
| `NightReach.narrow` | Every other rule has width at most $2^{n-3}-2$ |
| `NightReach.far_exact` | The rule with three groups has exactly two shortest scripts, of length $10\cdot2^{n-3}-34$ |

## What Lean does not cover

The passage from wires to the run rule is not formalized. It is the [determinant argument](../puzzles/hand_trial.md#reading-the-track-without-tracing-it) of the original note. The [numbers of shortest scripts](night_count.md), the exponential example at supply three with $2^{n-4}+8$ clicks and the statement that one script is shortest at all prices are proved by hand. Nothing here concerns a built board.

## Reading the older proofs again

We rederived the key lemmas of six notes by hand.

* [Hand Trial](../puzzles/hand_trial.md). The determinant reduction, the run rule and its two necessary conditions hold as stated.
* [Two locksmiths](night_law.md). The formula for a table of pairs, the growth rate, the list of all shortest scripts and the tuning range hold as stated.
* [Three washers](../puzzles/night_three.md). The transfer theorem is now in Lean. The claim that rows are frozen while the last washer is held is used in one sentence. Lean needs it as a separate lemma.
* [Counting](night_count.md). The recursion for waits is correct. It calls the removal of two fixed marks a bijection of walks. The short argument in [the edit note](night_gap.md#the-numbers-we-need) gives the reason.
* [Exponential edits](night_frame.md). All values, both block lengths and the two-washer argument hold as stated. The example is valid, but it is not the largest possible. The [maximum is $2^{n-3}$](night_gap.md).
* [Eleven Bells](../puzzles/hand_resume.md). The clock rule for both games, the parity count, the hardest score, the count of early programs, the averages and the long-run rate hold as stated.

## Reproduce

~~~text
python -B lab/night_formal.py --lean PATH_TO_LEAN
~~~

The [script](../../lab/night_formal.py) joins the three files in memory, checks them from source and prints the axioms of seven main theorems. It needs Lean 4.12 and about one minute. `NightLine.lean` also checks alone in about ten seconds. Every theorem in the three files depends on at most `propext`, `Classical.choice` and `Quot.sound`.

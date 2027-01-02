# Ring Census | What exact walk counts preserve

Two puzzles can agree on **the number of successful walks for every finite word**, yet disagree about whether a particular word can cover every edge. [Counts.lean](../../proofs/Counts.lean) checks the general counting theorem and two concrete separations for [Ring Census](../puzzles/rings.md). The three results use the same two six-stop networks.

## Counting successful records

A state $s$ has a natural terminal weight $F(s)$. For each label $a$ it has a finite list of transitions $(t,m)$ with destination $t$ and natural multiplicity $m$. Parallel choices add. A successful execution consumes the entire word. Its weight is the product of the multiplicities along the walk and the terminal weight.

$$
C_s(\epsilon)=F(s), \qquad C_s(aw)=\sum_{(t,m)\in \mathrm{row}(s,a)} m C_t(w).
$$

Unit multiplicities and a terminal weight of one only at the goal give ordinary successful walk counts. Labels and states can come from infinite types. Each transition list is finite, and each step consumes exactly one label.

For a quotient with finitely many classes, let $p$ assign a class to each state. Check two local conditions at every state $s$.

1. Its terminal weight equals that of $p(s)$.
2. For every label $a$ and class $d$, the total multiplicity of transitions from $s$ into class $d$ equals the total multiplicity from $p(s)$ to $d$ in the quotient.

Then $C_s(w)=C_{p(s)}(w)$ for **all** finite words. Here the right side is evaluated in the quotient. The proof inducts on the word. The induction hypothesis makes each continuation count depend only on the next class. Grouping the weighted sum by that class gives precisely the quotient recurrence.

| Declaration in `Counts` | Checked statement |
|---|---|
| `compareRows` | Matching class totals give equal sums for every function of the destination class. |
| `quotient` | A valid weighted partition preserves all word counts. |
| `equivalent` | States of two systems projecting to the same state of a common quotient agree on all word counts. |
| `fromRows` | Finite weighted start distributions also agree if their initial class totals match. |

The proof uses decidable equality on the classes and a list containing every class. It tolerates repeats in the list. These conditions suffice for equality. No claim of necessity or minimal quotient size is made.

## Four classes hide the ring partition

Use separate classes for start $S$, goal $T$, hub $H$ and the entire core $K$. The only nonzero terminal weight is one at $T$. The labels HS and HT distinguish the two leaf edges. P labels every spoke and R every ring edge.

| From | Label | To | Multiplicity |
|---|---|---|---:|
| $S$ | HS | $H$ | 1 |
| $H$ | HS | $S$ | 1 |
| $H$ | HT | $T$ | 1 |
| $T$ | HT | $H$ | 1 if returning from the goal is allowed, otherwise 0 |
| $H$ | P | $K$ | $n$ |
| $K$ | P | $H$ | 1 |
| $K$ | R | $K$ | 2 |

`Rings.partition` checks this quotient. `Rings.same_records` allows arbitrary functions giving two core successors at each stop, even if they coincide, and arbitrary hub entry lists of equal length $n$. For simple disjoint rings, list each stop once and use its two neighbours. No assumption about parity, connectivity or cycle lengths enters the counting argument. Both systems must use the same goal convention.

## Covering every edge with a fixed word

`Rings.Six.equality` compares the hexagon $abcdef$ against the triangles $abc$ and $def$, closing each cycle back to its first stop. Consider the 17-step record

$$
\mathrm{HS}\;(\mathrm{P}\,\mathrm{R}^3\,\mathrm{P})^3\;\mathrm{HT}.
$$

Both systems have $(6\cdot2^3)^3=110{,}592$ ordinary walks by independent choice of the entry stop and three ring steps on each visit. The exact edge mission asks to traverse every undirected edge at least once. For this word the leaves are forced. The six spoke uses must hit the six stops in some order.

* The hexagon admits trips $abcd$, $cdef$, $efab$. Their endpoints $a,d,c,f,e,b$ cover all six spokes. The three walks together traverse every ring edge.
* Each triangle visit contributes either zero or two endpoints in $abc$. Exactly three such endpoints are needed. This contradicts parity before one even checks the ring edges.

`Rings.Six.edgeSeparation` checks existence and impossibility directly for this trip format. `step_iff` checks the connection between each ring step and the network transition list. The fixed label pattern determines the hub and leaf movements. The theorem encodes the six spoke endpoints as a permutation and tests both orientations of every ring edge. It does not derive the general minimum tour length or implement a parser for arbitrary words.

## A shorter test for visiting every stop

A different mission remembers all visited core stops. `Rings.Six.census` stores the history, retains every transition and accepts only if all six stops have appeared. `Rings.Six.separation` evaluates the following counts in Lean for both goal conventions.

| Word HS P R⁵ P HT | Hexagon | Two triangles |
|---|---:|---:|
| Ordinary successful walks | 192 | 192 |
| Successful walks visiting every core stop | 12 | 0 |

There are six choices of entry and two directions at each of five steps. Visiting six stops leaves no room to reverse. The hexagon allows either direction from each entry, and the triangles confine the walk to three stops. This shorter test concerns vertices only.

## Reproduction and scope

Run `.\.puzzle_check\bin\lean.exe -j1 proofs/Counts.lean` from the project root. The file uses Lean core with `import Init`. It contains no admissions or custom axioms. Its claims concern discrete multiplicities and the specified observations. A physical implementation must separately establish which movements correspond to a step, whether other cues distinguish the rings and whether every claimed walk is mechanically possible.

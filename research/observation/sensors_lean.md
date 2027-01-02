# Passive scoring | How long can the first ambiguous record be?

A puzzle referee can score every complete play from sensor readings exactly when no two plays with the same report have opposite verdicts. The shortest counterexample has a sharp length bound. A three-state puzzle can hide its first error until the **fifth** reading.

| Ending rule | What to count | Last length that needs checking |
|---|---|---:|
| Players can pass through a terminal and continue | All $n$ states | $n(n+1)/2-1$ for $n\ge1$ |
| Every terminal has no outgoing step | Only the $h$ nonterminal states | $h(h+1)/2$ |

Count states **after** incorporating the mission's memory, hidden sheet choice and any other history affecting legality or the verdict. Include length zero in each test. An initially finished puzzle can already be ambiguous.

[The standalone proof](../../proofs/Sensors.lean) checks both upper bounds, the five-step example, a transfer rule and the Matchgate reader and memory lower bounds. [LongAmbush.lean](../../proofs/LongAmbush.lean) checks the families that attain both bounds at every size.

## Complete records and the paired test

A machine has a set of initial states, a transition relation $x\xrightarrow{e}u$, a predicate saying when a player may stop, and a Boolean mission result at each state. Different physical histories may end in the same state if it retains everything needed for these rules. A complete play starts in an allowed state and ends where stopping is permitted. Keep physically possible losing plays. Removing them can make an unreliable reader look perfect.

Each edge emits one report $r(e)$. Put direction, public actions and all selected sensor channels in that symbol. Labels can repeat. Silent transitions, timing cues and unreported changes of sheet during a move require a separate model. A passive scorer sees the whole report of a completed play. The score on an impossible report is immaterial.

Construct a graph of pairs of machine states.

1. Start from every pair of initial states. The two hidden sheets may differ.
2. Advance from $(x,y)$ to $(u,v)$ when $x\xrightarrow{e}u$, $y\xrightarrow{f}v$ and $r(e)=r(f)$.
3. Report a failure where both states allow stopping and their mission verdicts disagree.

`Sensors.pair` and `unpair` convert between synchronized paths and actual pairs of equally reported walks, preserving length. `product` proves that an exact Boolean scorer exists if and only if there is no such failure. Its existence proof accepts a record if some winning complete play produces it. In the absence of failures every other complete play producing that record agrees. This proof uses classical logic. On a finite enumerated machine one can compute the score by tracking the set of states reachable after each reported symbol, then checking for a winning terminal.

Paired observations have precedents in [Jiang and colleagues' work on diagnosability](https://doi.org/10.1109/9.940942) and [weighted pair graphs for observability](https://arxiv.org/abs/1405.6780). The question here is a verdict at the moment the play ends. No waiting period for eventual diagnosis is allowed. See [sensor synthesis](sensor_synthesis.md) for choosing the reports.

## Why the diagonal matters

Interchanging the two histories preserves disagreement. If a shortest path to disagreement revisits an unordered pair, delete the intervening segment. When the second occurrence has the two states interchanged, swap the remaining histories before splicing. The resulting path is shorter and still ends in disagreement. The new report may differ from the original one, which is permissible when seeking the first ambiguous report of **any** kind.

There are $n(n+1)/2$ unordered pairs including diagonal pairs. A length-$k$ path visits $k+1$ pairs. A diagonal can still lead to an error when two different physical steps out of the same state produce the same report. With forced stopping, every pair before the last consists of two nonterminals. Only those $k$ pairs need slots among the $h(h+1)/2$ possibilities.

`flip` and `shortest` check the argument by removing one pair from a covering list at each induction step. `bounded` permits a supplied list in either orientation. `triangleCover`, `triangleSize`, `horizon` and `firstHit` produce the numerical bounds. Repeated entries in a state enumeration merely weaken the resulting estimate. A breadth-first search of this product can keep one predecessor and both physical edge IDs per reached pair. When using unordered pairs, retain the orientation change too.

## A five-step ambush

Start at A. Stopping at B loses and stopping at C wins. Continuing is allowed at both. Each table entry lists the possible next states after a report. A dash means there is no such move.

| State | Left | Right | Reset |
|---|---|---|---|
| A | A | B | — |
| B | C | — | — |
| C | — | C | A or B |

The two reset edges are physically different. Their reports coincide. **Right, Left, Reset, Left, Right** produces the two paths A–B–C–A–A–B and A–B–C–B–C–C.

Here is a short independently checkable certificate of minimality.

| Pair | AA | BB | CC | AB | AC | BC |
|---|---:|---:|---:|---:|---:|---:|
| Lower bound on remaining steps | 5 | 4 | 3 | 2 | 1 | 0 |

At any disagreement the bound is zero. No synchronized step decreases it by more than one. `Potential` and `lower` verify the general certificate rule. `Sharp.certificate` checks the table against every pair of transitions and `Sharp.attained` checks both the witness and its lower bound. The negative result applies even to a referee with unlimited memory.

## Sharp families for both ending rules

For optional stopping, take $n\ge2$ states numbered $0$ through $n-1$, starting at zero. State $n-2$ permits a losing stop and $n-1$ a winning stop. All other stops are forbidden. Use a different report for each instruction below, shared only by the transitions in that instruction.

* For each $i<n-1$, allow $i\to i+1$ under a private report.
* At $n-1$, allow two equally reported edges leading to $0$ and $1$.
* List the pairs $(i,j)$ with $i<j$ in lexicographic order. For each consecutive pair of entries $(i,j),(u,v)$, give one new report to $i\to u$ and $j\to v$. Enable it nowhere else.

Before the two histories diverge, they must reach $n-1$. Every individual transition increases the state number by at most one, so this requires at least $n-1$ steps. The private forward moves achieve that length. Divergence takes one more step and yields $(0,1)$. At each distinct pair the only common report advances to the next pair, until the last pair $(n-2,n-1)$ where stopping disagrees. The first ambiguity therefore costs exactly

$$
(n-1)+1+\binom n2-1=n(n+1)/2-1.
$$

For forced stopping use the construction with $h\ge2$ states, make them all nonterminal and append two new terminals. A fresh report takes $h-2$ to the losing terminal and $h-1$ to the winning terminal, with no other source. Disagreement requires one extra step from the last distinct pair. For $h=1$ use one equally reported fork to the two terminals. For $h=0$ make both terminals initial. These families use unrestricted report alphabets and directed edges.

## What the two selectors must reveal

Matchgate lets the player choose any pin $i$ outward and independently any pin $j$ on the return. The two reports carry $g(i)$ and $h(j)$ with the direction indicated. For an arbitrary Boolean payoff matrix $F$, `Matchgate.matrix` checks that exact scoring is equivalent to

$$
g(i)=g(i')\ \land\ h(j)=h(j')\quad\Longrightarrow\quad F(i,j)=F(i',j').
$$

In particular, if winning means $i=j$, **both readers must distinguish every pin**. A collision on the outward reading hides the difference between $(i,j)$ and $(j,j)$. The same argument works for the return. Conversely, distinct readings on each side determine both pins, even if the two codebooks differ. `Matchgate.twoReaders` checks this equivalence. `Matchgate.memory` also shows that any deterministic memory saved after the first report must distinguish every pin. Thus $m$ pins require at least $m$ intermediate memory states.

More generally, `refineReport` proves that a correct scorer survives any refinement from which the old report can be recovered symbol by symbol. The machine and the mission must stay fixed. Changing a reader in a way that also blocks moves needs a fresh analysis.

## Reproduction

Run `.\.puzzle_check\bin\lean.exe -j1 proofs/Sensors.lean` from the project root. The file imports only `Init` and adds no axioms or admissions. The argument certifies the specified discrete records. A physical prototype must establish what emits one event, which cues are observable, and which losing and winning histories are possible.

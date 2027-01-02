# The Fifth Question

**Identify a concealed mechanism and open it without resetting.** Four questions always identify the secret. When a blocked press costs eight points, the best four-question plan costs 25 points in the worst case. Allow a fifth question and the optimum falls to **23**.

The trick is what happens after a question. If the switch engages it stays up. A blocked switch returns to where it started. A player can choose which of two complementary tests to attempt, so the same information can leave the hands in different positions.

This game uses the [seven hidden boards](../spaces/face_twin_census.md) with their original legal settings. All seven have 1,800 shortest solutions and identical pairwise timing statistics. The player never gets those tables. The player has the actual board and may try to move it.

## Play at a table

Use seven reversible counters labeled **1 through 6 and G**, a keeper, and the concealed card described below. Each counter has an on and an off face. Put G on, the six numbers off. The keeper picks one secret for the whole attempt. The player can see the counters at all times.

1. Choose **one** counter and try to flip it. If legal, flip it and leave it there. Otherwise it stays where it was. The only reply is engaged or blocked.
2. An empty panel is forbidden. With G off, any nonempty collection of numbers is legal. With G on, zero, one or two numbers always work, four or more never work, and three require the hidden test. This applies equally to adding a third number and to switching G on over three numbers.
3. Name the secret and finish with exactly the six numbers on and G off. Both conditions are required. A wrong declaration loses. No resets, simultaneous flips or free peeks are allowed.

Try these challenges before reading the plans. Each counts a blocked attempt as one deliberate stroke unless specified otherwise.

| Challenge | Guarantee to beat or match |
|---|---:|
| Name the board, stopping anywhere | 7 strokes |
| Name the board and restore G alone | 10 strokes |
| Name the board and open | 12 strokes |
| Open and identify, paying 1 per engagement and 8 per block | 23 points |
| Open and identify using at most two retreats and at most two blocks | Possible, even though no linear price uniquely selects the required plan |

A **retreat** is a successful move away from the open target, either turning a number off or turning G on. The fourth challenge is a game tariff. It makes no claim that a blocked finger motion literally travels eight times as far.

### One tactile card for each secret

Use a three-by-three array of locations with rows 1, 2, 3 and columns 4, 5, 6. Give the panel one more location near the edge. A keeper can set up a folded card with a thin spacer, loose counters in shallow pockets, and a cover that admits a blunt probe at one location at a time. A counter gives a shallow stop, an empty pocket a deep stop. Keep the card hidden. For the simplest trial a keeper consults the pattern and supplies the same two stops using a little sliding tray beneath a single opening.

| Secret | Locations with a shallow stop |
|---|---|
| H | Edge only |
| 456 | 14, 25, 36 |
| 465 | 14, 26, 35 |
| 546 | 15, 24, 36 |
| 564 | 15, 26, 34 |
| 645 | 16, 24, 35 |
| 654 | 16, 25, 34 |

For each numbered secret the three digits give the respective columns selected in rows 1, 2 and 3. Consult a location **only** when an attempted toggle would leave G and exactly three numbers on. The proposed triple sets both the location and how to interpret its stop.

| Proposed triple | Location | Engages if |
|---|---|---|
| 456 | Edge | Shallow |
| 123 | Edge | Deep |
| One of 123 and two of 456 | The single row and the missing column | Shallow |
| Two of 123 and one of 456 | The missing row and the single column | Deep |

For example, 145 and 236 both test location 16. Exactly one will engage. On 645 it is 145. On H it is 236. The player already knows which test is being tried, so feeling the stop instead of hearing the verdict adds no information. These rules follow from the complementary exchanges defining the [seven boards](../spaces/face_twin_census.md#pick-a-board). The [checker](../../lab/test_active_probe.py) also compares all 140 secret/triple pairs directly with the original lists.

The tactile card is a physical referee with player-enforced motion rules. Keep the keeper's hands hidden and forbid sweeping for other bumps, weighing the card or looking through it. An automatic mechanical interlock would additionally have to select the correct pocket from the current switches, reverse its effect on complementary triples, and allow every legal withdrawal. The [gate construction](../spaces/face_gate.md) addresses legal switch settings. The available observations and cost of settling still require separate tests.

**Build a secret by solving another puzzle.** Every filled rail from [Three Empty Seats](../spaces/incidence_assembly.md#how-the-fit-builds-a-hidden-rule) defines one of these cards. The 456/123 tile supplies the edge stop when 456 faces up. Each other tile supplies a shallow stop when its one-row, two-column face is up. Read the single row and missing column just as above. The 90-move rail starts with dots 34, 26, 15, hence secret **564**, and ends with dots 25, 36, 14, hence secret **456**. The secret named 456 actually rejects the triple 456. For blind play have the keeper solve or select a full rail privately, then freeze the arrangement during diagnosis.

## Four strategy cards

Read **24·1** as “put 2 and 4 on with G, then try 1.” Set the pair by moving one switch at a time. Keep shared numbers up. In the tables every new pair after a successful probe is obtained by lowering just one of the three numbers. After a block the same pair stays put. An arrow to another row means continue there. A secret in the table means name it, switch G off, then raise all remaining numbers.

### Card A · one retreat

| Row | Try | Engaged | Blocked |
|---|---|---|---|
| A1 | 45·1 | A4 | A2 |
| A2 | 45·2 | A5 | A3 |
| A3 | 45·3 | A6 | H |
| A4 | 14·2 | 645 | 654 |
| A5 | 24·1 | 465 | 564 |
| A6 | 34·1 | 456 | 546 |

The first three tries ask which row holds column 6. If none does, the answer is H. Otherwise one more comparison separates the two remaining secrets. On 546 the first two attempts block, 3 engages, then 5 is lowered and 1 blocks. Including the initial pair, that is seven strokes to identify. Lowering 3 and 4 restores G alone in two more strokes. On 456 the last attempt engages and all three numbers must be cleared, taking ten strokes overall. Opening from 34 on 546 takes five more, for twelve in total.

### Cards B and C · share a start

| Row | Try | Engaged | Blocked |
|---|---|---|---|
| Start | 24·1 | Next | Right |
| Next | 14·3 | Choose the preselected card's ending | Left |
| Right | 24·5 | 564 | 654 |
| Left | 14·5 | 645 | 546 |
| B ending | 34·2 | H | B final |
| B final | 34·5 | 456 | 465 |
| C ending | 13·2 | C final | H |
| C final | 12·5 | 456 | 465 |

At the fork the counters show 134 and G. Card B keeps **34** and asks for **2**. Card C keeps **13** and asks for **2**. Both distinguish H from the same two numbered boards, with opposite consequences. A setting in which another question is needed can cost either a block or an additional retreat.

### Card D · buy another question

| Row | Try | Engaged | Blocked |
|---|---|---|---|
| D1 | 24·1 | D2 | D6 |
| D2 | 12·3 | D3 | H |
| D3 | 13·5 | D4 | 456 |
| D4 | 35·2 | D5 | 546 |
| D5 | 23·4 | 645 | 465 |
| D6 | 24·5 | 564 | 654 |

An early block confines play to the cheap side of the tree. Two blocks occur together only on 654, requiring no retreat at all. On 465 the first four questions engage and the fifth blocks. Four retreats mean 15 engaged strokes. At eight per block these two very different plays tie at 23.

## Exact price of a blocked press

Let an engagement cost one and a block cost \(b\ge0\). The opening target differs from the initial state in all seven switches. A complete play with r retreats and f blocks therefore costs

\[
7+2r+bf.
\]

The player must succeed on every secret. The following table gives the entire set of undominated guarantees in the sense defined below.

| Card | Most informative questions | Retreat profile | Worst price |
|---|---:|---|---|
| A | 4 | (1,1,1,1) | \(9+3b\) |
| B | 4 | (2,2,2) | \(11+2b\) |
| C | 4 | (3,3,1) | \(\max(13+b,9+2b)\) |
| D | 5 | (4,4,0) | \(\max(15+b,7+2b)\) |

The first entry of a **retreat profile** is the largest number of retreats on any play. Entry j, numbering from zero, is that maximum over plays with **at least j blocks**. Stop the list when no play qualifies. In particular C guarantees three retreats overall and at most one retreat if two blocks occur. The largest price is the maximum of \(7+2v_j+bj\) over present entries of profile v. Each play is covered by its actual block count, and each present entry is witnessed by a play paying at least that many blocks.

Taking the least of the four prices gives a five-piece answer.

| Block price | Optimal guarantee | A card to use |
|---|---|---|
| 0 through 2 | \(9+3b\) | A |
| 2 through 4 | \(13+b\) | C |
| 4 through 6 | \(9+2b\) | C |
| 6 through 8 | \(15+b\) | D |
| 8 and above | \(7+2b\) | D |

With a limit of four informative questions the C line \(9+2b\) continues beyond 6. Hence **a fifth question helps exactly when \(b>6\)**. A player may still finish much earlier depending on the secret.

**Why keep B?** It ties for cheapest at \(b=2\) and never wins outright. Yet it is the only undominated profile that guarantees at most two retreats **and** at most two blocks. Price each resource separately and that design can be missed. This is the distinction between budgets and linear prices in [Soundings](../background/universal.md#soundings), here applied to worst-case branches of a strategy.

## More panels, one secret

Put two or three sets of counters on the table and use the **same concealed card** for all of them. Open every panel and identify the common secret. One switch on one panel moves per stroke. The player may change panels freely. No extra marks record a previous attempt unless the player chooses to keep notes.

The new challenge is to win **without any retreat**. Two panels suffice. With three, even the number of blocked presses reaches its absolute minimum.

When a question engages and another question is due, leave the resulting triple untouched if a fresh panel is available. Use that panel to set the next pair. On a block continue at the same pair. Once the secret is known, finish each panel moving only toward its goal. For an untouched panel, raise a first number before turning G off.

| Panels | Undominated profiles | Best worst price beyond seven per panel |
|---:|---|---|
| 1 | A, B, C, D above | Subtract seven from the preceding price table |
| 2 | (0,0,0,0), (1,1,1), (2,2,0) | \(\min(3b,\max(4+b,2b))\) |
| 3 or more | (0,0,0) | \(2b\) |

The two-panel profiles are obtained by A, B and C respectively, keeping the first successful triple aside when needed. The middle profile ties at \(b=2\) and matters under separate budgets. Card B uses at most two retreats on one panel. Two spares eliminate them both. This realizes the third row for every panel count at least three.

**Why a fourth panel cannot help.** Some play must incur two blocks. Otherwise a first informative question must leave at most one candidate in its blocked branch. Every mixed triple splits the seven secrets two against five. The only singleton split isolates H, so the first block would have to isolate H. Among the six remaining secrets every informative question splits two against four. The next blocked branch would still need another distinction, making a second block possible. This contradicts the proposed guarantee.

**Why two panels still need three blocks if retreats are forbidden.** Each successful informative question leaves a triple with G on and exhausts one panel. Another test on that panel would require lowering a number or turning G back on. Thus each branch can have at most two successful questions. If it also has at most two blocks, its binary decision tree has at most \(\binom{4}{2}=6\) leaves. In general the leaf bound with a successes and c blocks is \(\binom{a+c}{a}\). Either allowance zero permits one leaf, and the two child bounds add by Pascal's rule. Seven possible secrets require seven leaves. This argument uses different limits for the two outcomes, even though a probe gives only one bit.

## Why the search covers all strategies

The [finite checker](../../lab/test_active_probe.py) computes profiles by induction on the remaining secrets. A separate bounded search verifies the three ordinary stroke limits without the following reduction.

**State.** Retain a nonempty set C of compatible secrets and the visible setting of each panel. A deterministic command has a unique result on each secret. After a given observation history every remaining secret is genuinely possible. A worst-case branch always has a fixed secret witnessing it. Restrict attention to strategies terminating on all seven. No random choice can improve a guarantee required for every possible outcome.

**Silent preparation.** Call a toggle informative if it engages on some remaining secrets and blocks on others. Other blocks leave everything unchanged and may be deleted. Between informative questions, every engagement must be legal on all of C. For two nonempty settings X and P common to C, the shortest common route has Hamming length \(|X\mathbin{\triangle}P|\).

- If they intersect, lower the surplus switches then raise the missing ones. Every intermediate setting is a nonempty subset of X or P.
- If they are disjoint, retain a single switch of X, raise a single switch of P, then lower the last switch of X and complete P. Every pair is legal, including a number with G.

Every differing switch has to change. Thus the shortest route also minimizes retreats. For multiple panels postpone silent moves on other panels until needed. They commute with the current probe and remain valid in any smaller candidate set. The proof depends on independent settings and no timer or extra observations.

**Next question.** An informative target Y always consists of G and a numbered triple. Its legal one-toggle predecessor P must drop one of these four switches. A larger predecessor is illegal on every board. The search tries all twenty triples and all four predecessors, including a numbered triple without G. Preparing a working panel at X for P costs

\[
s=|(X\mathbin{\triangle}P)\cap(P\mathbin{\triangle}\mathrm{Open})|
\]

retreats. A successful probe contributes another \(t=1\) retreat if it turned G on and zero otherwise. Restrict C to the yes secrets and continue from Y, or restrict C to the no secrets and continue from P with one more block.

**Induction.** Once a secret is known, every panel can finish without another retreat, giving profile (0). Otherwise each question strictly shrinks C. Six questions suffice to cover every reduced tree, since a split loses at least one of seven candidates. For yes and no continuation profiles u and v, the parent entry is

\[
w_j=s+\max\big(t+u_j,\ v_{\max(0,j-1)}\big).
\]

An absent entry means minus infinity. A blocked outcome itself supplies the first block. Trying every pair of child profiles constructs every relevant parent profile. Discard a profile if another is no larger at every entry, treating missing entries as before. Future combinations are monotone in each child, so this cannot discard a necessary guarantee. Equal profiles need just one representative. For two panels it is safe to sort their settings, since exchanging their names preserves all continuations.

**Checks.** Run from the project root with Python 3.10 or newer.

    py -3 -B lab/test_active_probe.py -v

The five tests check the tactile card against the original seven boards, replay each strategy, verify the complete profiles for one and two panels, and test a three-panel construction. For the direct one-stroke check, start at G with a remaining allowance. A command works if all its possible outcomes work with one fewer stroke. At zero allowance demand identification and the chosen terminal condition. The checks succeed at 7, 10 and 12 and fail at one less in each case. This includes toggling G whenever allowed, even though the four strategy cards keep it on during diagnosis.

## Interpretation and limits

Choosing observations from the information already obtained has substantial precedent. [Thorsley and Teneketzis](https://web.eecs.umich.edu/~teneket/pubs/ActiveAcquisition-2007.pdf) study paid sensing for diagnosis and control. [Haddad, Lefaucheux and Schwoon](https://doi.org/10.4230/LIPIcs.CONCUR.2026.37) analyze diagnosis with costs and rewards. [Crosscheck](../puzzles/tactile.md) also changes the arrangement with a probe. Here success and failure themselves lead to different physical starting points for the next test. The claims concern these rules and boards, with no assertion of historical priority.

For a mechanical trial, record attempted switch, settled position, report, and whether the probe can be fully released before the next command. Check that every block returns to precisely the previous setting and that a shallow and a deep stop are recognizable without revealing which other catches are near. Score a blocked stroke including its withdrawal. No information is available from a partial stroke in the proof. If a player can feel two nearby catches before deciding whether to commit, keep partial pressure while probing another location, or hear which mechanism resisted, recompute the policy with those controls and reports. The point tariff and the proposed physical card make no guarantee about travel length, force, wear or printed part performance.

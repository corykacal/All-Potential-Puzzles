# One bendy strip: w bends to show a rule, w times w bends to play it

Status: the rows marked Lean in the table are accepted by Lean, the others are written proofs. Read a second time, with repairs listed at the end. The place of this note among string, wire, hinges and paper is in [soft_parts.md](soft_parts.md).

A bendy strip lies in a channel and passes a row of plates. Seen from outside only the plates move. Such a strip can enforce a rule on any number of plates at once, as long as the rule can be checked while walking along the row with a bounded memory. It adds no puzzle that sliding blocks don't have, since all its motions can be taken back and it plays like a finite machine (see [the bridge](soft_parts.md#the-bridge)). It can save parts. One strip does a job for which the number of hidden rigid parts has to grow with the row, if each of them has a bounded number of places. The strip has one more site for each plate, so its shapes also grow in number with the row.

The surprise is the price of motion. A strip with w bends at each site may have room exactly for the legal settings and still get stuck, because its shape before a move and its shape after the move don't connect. With **w times w bends** it never gets stuck. For some rules nothing less is enough.

## The model

There are n plates in a row. The strip has a site before the first plate, between neighbors and after the last plate. At each site it has one of finitely many bends. Each plate decides which bend before it goes with which bend after it. In one step one plate moves while the strip rests, or the strip changes its bend at one site while the plates rest.

A strip **shows** a rule when it has a fitting shape exactly for the legal settings. It **plays** the rule when also every legal move of one plate is possible, after some bending, from every shape that the strip may have, and nothing else is possible. In the words of `Motion.lean`, the mechanism is the puzzle of the rule (`Mech.Is`).

## The theorems

Those marked Lean are in [FlexiblePart.lean](../../proofs/FlexiblePart.lean).

| Statement | Status | Name |
| --- | --- | --- |
| If some strip with w bends shows a rule, some strip with w² bends plays it. | Lean | `square_plays` |
| For every w there is a rule on two plates that w bends show and that no strip with fewer than w² bends plays. | Lean | `share_shows`, `square_needed`, `square_least` |
| A family of rules on rows of any length is played by strips with a bounded number of bends exactly when the number of kinds of pasts is bounded. | Lean | `playable` |
| The strip adds no puzzle. It plays like a finite mechanism, and every step can be taken back. | Lean | `Strip.small`, `Strip.fair` |
| "In each of k groups of r plates at least one is on" is played by one strip with four bends at each site, for every k. | Lean | `groups_plays` |
| If m hidden rigid parts with q places each enforce this rule, then r^k ≤ 2^k q^m. If the plates don't touch each other, then r^k ≤ q^m. The first bound says nothing for r = 2. | Lean | `rigid_price`, `rigid_price_apart` |
| For all mechanisms: m hidden parts with q places need q^m to be at least the number of states that look the same and that some play can tell apart. | Lean | `hidden_price` |
| For all mechanisms that play like a finite one: the least number of states is the number of states that some play can tell apart, and it is reached. | Lean | `fewest_states` |
| Replacing a strip with n hidden snaps by real rigid bodies takes at least about n / log(nc) bodies with c faces. | written | below |

A **past** is a setting of the plates before a cut. Two pasts are of the same kind when they allow the same settings after the cut. So "at most k of n plates are on" has at most k+2 kinds, for every n, and a strip can follow it. "The left half equals the right half" has 2^(n/2) kinds in the middle, and no bounded strip follows it.

## Why it works

**Upper bound.** Read a pair of bends u, v as a claim about the plates before this site. Either "u and v are both possible here" or "u or v is possible here". Together with the single bends there are w + w(w-1)/2 + w(w-1)/2 = w² claims. Two claims fit a plate when the first one implies the second one.

Let plate i move. The old strip has a shape s before the move and a shape t after it. Sweep from the front to plate i and write "s and t" at each site. Then sweep from the back to plate i and write "s or t". Now the strip fits before the move and after it, and the plate is free. Each site changed once. In the same way every shape can be turned into an old shape, so all shapes for one setting are connected.

**Lower bound.** Two plates carry cards with one or two of w names. The setting is legal when the cards share a name. The strip between them only has to carry a shared name, so w bends show the rule. Now let the second card be {u, v} and let the first one change from {u} to {v}. The strip rests during this move, so one bend fits both. Exchange the plates for the other kind of move, and take {u} on both plates for the single bends. Any two of these w² bends are different. If they were the same bend, the front of one setting and the back of another one would fit together and give an illegal setting.

**A small case.** Three plates, not all in the same place. Two bends show this rule. To play it a strip needs three, by the same argument (written). After the first plate one bend has to go with 0 followed by both 01 and 11, one with 1 followed by 00 and 10, and one with both 0 and 1 followed by 01.

**Rigid parts.** Fix the hidden parts. Solids only keep each other out in pairs, so the settings that are left are closed under majority votes of three. Take the settings with exactly one plate on in each group. If three of them with different plates in one group went with the same hidden position, then their majority would have this group all off. So one hidden position serves at most 2^k of the r^k settings. If the plates don't touch each other, it serves one. This bound is exact for q = r: k dials with r places are enough, when a dial may turn from any place to any other one. Each dial stands at a plate that is on (written).

**Real solids, with turning (written).** Let a strip have n places where it snaps, with the snaps hidden and with plays that can find out each of them. Then 2^n states look the same and some play tells any two of them apart. Let m rigid polyhedra with at most c faces each, in a room with at most c faces, do the same, with plays that can be taken back. Two arrangements that are joined by a motion during which nothing visible changes are twins (`twins_of_still`). So the region of arrangements with this look has at least 2^n connected pieces. Whether two polyhedra overlap is decided by the signs of a number of polynomials of bounded degree that is at most a constant times c². There are at most a constant times m²c² of them, in 7m variables. By the bound of Basu, Pollack and Roy there are at most (Cm²c²)^(7m) pieces. We may take m at most n, since n blocks are enough. Hence m is at least a constant times n / log(nc). In the other direction n small sliding blocks hold the n bits. The argument needs that the look too is decided by the signs of a bounded number of such polynomials for each body.

## What was known

- The sets that are checked along a row with bounded memory are the regular ones, and counting kinds of pasts is the theorem of Myhill and Nerode. `playable` adds that motion costs at most a square.
- The rule on a row without motion is treated in [memory_cuts](../boards/memory_cuts.md), with the exact test for the widths at all cuts together.
- Wrochna, [Reconfiguration in bounded bandwidth and treedepth](https://arxiv.org/abs/1405.0847), Theorem 3: for some fixed graph it is PSPACE-complete to decide whether two walks are joined by changing one vertex at a time. So for a strip taken as it is, the question whether two shapes are connected can be very hard. After squaring the answer is always yes.
- Basu, Pollack and Roy, [On the number of cells defined by a family of polynomials on a variety](https://www.cambridge.org/core/journals/mathematika/article/on-the-number-of-cells-defined-by-a-family-of-polynomials-on-a-variety/40DAD1B15D78A7A5EC77BCE70601CC0B), bounds the pieces of all sign conditions of s polynomials of degree d in k variables by s^k (Cd)^k for a constant C. A later paper by the same authors, [An asymptotically tight bound](https://arxiv.org/abs/math/0603256), has the leading term (2d)^k s^k / k!. Only the abstracts were read.
- Bense and van Hecke, [Complex pathways and memory in compressed corrugated sheets](https://arxiv.org/abs/2106.14441), press a corrugated rubber sheet. Its states are described by bits that snap and influence each other. This is a real flexible part with a row of snaps.
- For one hidden variable with many values see `hidden_variables` in the index of known results. For hidden straight bars and "at least one of k" see [hidden_two_thirds](../bars/hidden_two_thirds.md).

No earlier result with the exact square was found. Three web searches on walks, automata and reconfiguration and the index of this repository were checked. The abstracts or theorem statements were read, not the whole papers.

## What is not covered

- Bends are ideal. A change between any two bends at one site is one step. A real strip passes through bends in between, and with many bends these could touch a plate. A bend at one site changes here without any change at the other sites. A real strip has a fixed length, so more bend at one place leaves less at another unless an end is free. A springy strip also goes back to its favorite shape, and then it forgets its note.
- No shape is given for a gate. A gate may be any relation between two bends and a place of the plate.
- In the lower bound a plate may go from each place to each other one. A straight track works as well if the needed pairs of places are neighbors and a place that is always legal lies between two such pairs (written).
- Rubber sheets and cloth that pass plates in two directions. Their sites form a net and not a row.

## For a designer

**The building block** is a strip in a slot behind a row of sliders. It keeps one running note, such as "a slider of this group is on" or "two are on so far". You can add sliders without adding parts.

**Give it slack bends.** If the strip blocks a move that should be legal, add bends that stand for "both" and "either". Two bends need at most four.

**A combination to try:** a strip with a groove that snaps at each site, behind a row of plates. The plates then share one note along the row, and each groove keeps a hidden bit of its own.

## Open

- Are w² bends also needed when every plate has only two places? First step: compute the least number for w = 2 and all rules on four plates.
- How many bends does a rule need exactly? w² is the worst case over all rules. First step: test whether the bound by counting legal moves at a cut is reached for all rules on three plates.
- Sheets. Replace the row by a net of sites. First step: decide whether a bounded number of extra bends is enough on a strip two sites wide.

## Second reading

Every definition and main statement was compared with this note, and the file was run again. It has no gaps and uses only the three usual axioms. For "not all three alike" the program `lab/soft_parts.py` found that each of the two inner sites needs 2 bends to show the rule and at least 3 to play it, as the note says.

| Claim | Verdict |
| --- | --- |
| `square_plays`, `square_needed`, `square_least` | Right. The hypothesis is met by `share_shows` for every w, so the lower bound is not empty. |
| `playable` | Right. |
| `Strip.small`, `Strip.fair` | Right. The step to a box of blocks is the written bridge. |
| `groups_plays`, `rigid_price`, `rigid_price_apart` | Right. Both bounds need a bound q on the places of each rigid part. The summary did not say so. |
| `hidden_price`, `fewest_states` | Right for all mechanisms. |
| n / log(nc) bodies | Right as a written proof. It uses only the bound on connected pieces. |
| Gates and bends | A model and not a drawn object. The strip is a chain of independent sites. Fixed length and spring force are left out, and the note now says so. |

Checked in the sources: Theorem 3 of Wrochna and the abstract of Bense and van Hecke. Not checked: the exact constant in the bound of Basu, Pollack and Roy, which the proof does not use.

# Information in physical puzzles

**One hidden plate. Eight possible positions. How many probes reveal its position?** With the same eight choices the answer can be three, four, six, seven or impossible. It depends on which questions the hardware can ask and what can go wrong with an answer.

This note treats a **fixed secret** and repeatable experiments. A probe returns a clue and the secret stays put. For a probe that can move the part, a concealed latch that remembers actions, or a goal of reaching a position without identifying it, see [Hidden mechanisms](hidden_state.md). The examples here are mathematical designs and checks. None is a report of a physical trial.

## Measuring a question

List the possible secrets X, legal experiments q, observable answers Y and cost of each experiment. Specify whether the player must name the secret, name a property of it or demonstrate a successful final setting. An experiment can be worthwhile even when its own setting has already been ruled out as the answer.

For a deterministic readout, q partitions the candidate set S into cells Sᵧ containing the secrets that answer y. Three useful scores measure different things.

| Objective | One-step score | What it misses |
|---|---|---|
| Reduce the worst remaining candidate count | Minimize the largest cell size | Legal follow-up questions can be poor in a small cell. |
| Gain information on average | Maximize H(X) − Σᵧ P(y) H(X given y) | An unlikely branch may still take many probes. |
| Decide which final action to take | Minimize expected loss after using the answer, including test cost | The loss assigned to a wrong action has to be specified. |

With probabilities pᵢ, entropy in bits is H = −Σ pᵢ log₂ pᵢ, taking the zero terms as zero. For fixed q and deterministic answers, information gain equals answer entropy. With noisy reports it is H(Y) − H(Y given X). An independent fair click has one bit of output entropy and zero information about the secret. For a uniform secret and deterministic clues, the expected remaining candidate count is Σᵧ |Sᵧ|² / |S|. These criteria need not choose the same probe. See [Shannon on entropy and noisy channels](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf) and [Lindley on comparing experiments by expected information](https://doi.org/10.1214/aoms/1177728069).

**Guaranteed identification.** With N possible secrets, free declaration, unit-cost questions and at most b ≥ 2 answers each, t questions give at most bᵗ leaves. Thus t ≥ ⌈logᵦ N⌉. A prior cannot lower that worst-case bound while every secret remains possible. For truthful deterministic identification the expected number of questions is at least H(X)/log₂ b, by the prefix condition on the leaves of a decision tree.

**Exact test.** At a singleton stop. Otherwise try each legal informative question and take one plus the largest optimal depth of its nonempty cells. Choose the smallest such value. If two secrets agree on every legal experiment, separation is impossible. For the expected cost version, replace the maximum by the probability-weighted mean and add the actual test cost. These recurrences assume the same experiment menu is available after every reading. If moving the probe has a cost, retain its current location too. Choosing the next physical contact has been studied in [Hebert and colleagues' tactile localization work](https://authors.library.caltech.edu/records/t60xc-s6g82).

### A perfect first split can be a bad choice

A concealed stop is in one of ten equally likely sockets. The reader can ask whether it is in any one socket or in one of five fixed groups.

| Group | Sockets |
|---|---|
| A | 1, 2, 3, 4, 5 |
| B | 1, 6 |
| C | 2, 7, 8, 9 |
| D | 2, 7 |
| E | 3, 10 |

A gives a full bit. After a yes, every remaining informative test isolates just one of the five, so the worst case takes five questions including A. Starting with B takes **four** at worst. A yes leaves two possibilities. After a no, C divides the remaining eight into two fours. D bisects the yes branch of C and E bisects the no branch. One singleton test resolves the final pair. Three questions cannot cover ten secrets. The unbalanced first question therefore achieves the optimum.

This supplies a small design test for a puzzle generator. Retain a particularly misleading first move only after computing the cost of its best continuation.

## Eight positions behind a shutter

Place one marker under a cover at one of eight equally spaced positions, numbered 0 through 7. The player may insert a stencil and see **one combined yes or no** indicating whether a marked position lies under a hole. No location, brightness, insertion resistance or incidental light may be visible. A possible realization would collect all transmitted light into one diffuse indicator hidden behind a baffle. A person reading a query card behind a screen can test the logic first.

One probe costs one action. The marker remains fixed. The player gets one free final declaration, and a wrong declaration loses. The stencil families below are alternatives. A count for a preset list applies when that list must be chosen before observing any result.

### Contiguous windows and adaptive sensing

Let window k cover positions k through k+3 modulo 8. With truthful answers, three adaptive probes suffice. Ask window 0, then 2. The four possible remaining pairs are {0,1}, {2,3}, {4,5}, {6,7}. For the surviving pair ask the window beginning at its odd member. The binary leaf bound proves optimality.

A preset list needs **four** windows. Each window changes answer across exactly two adjacent boundaries of the ring. Distinguishing every neighboring pair requires all eight boundaries. Windows 0, 1, 2, 3 suffice, with answer strings 1000, 1100, 1110, 1111, 0111, 0011, 0001 and 0000 in position order.

If the reader's yes and no may have been exchanged for the entire game, no number of these windows suffices. A marker at j with reliable polarity and one at j+4 with reversed polarity give the same answer to every query. Adaptive choice cannot separate identical histories.

### Separated apertures and a deceptive reader

Write each marker position as a three-bit vector x. Offer seven stencils, one for each nonzero three-bit vector u. The stencil has a hole at x exactly when the number of shared 1 bits in u and x is odd. Each stencil has four holes. For example, 001 selects {1,3,5,7} and 011 selects {1,2,5,6}.

Two distinct faults are allowed in the experiments below. **Reversal** exchanges yes and no for the whole session. **One false reading** flips at most one individual answer after any reversal. The player knows the fault model, never the fault location. The goal remains to identify x.

| Fault model | Exact worst-case probes | Preset stencils that suffice |
|---|---:|---|
| Reliable | 3 | 001, 010, 100 |
| Unknown reversal | 4 | 001, 010, 100, 011 |
| One false reading | 6 | Any six of the seven |
| Both faults | 7 | All seven |

**Why the preset lists work.** The first three reliable answers give the bits directly. With reversal alone, the parity of answers to 001, 010 and 011 reveals whether reversal occurred. Those three true answers always contain an even number of yeses.

For all seven probes, different marker positions disagree in four answers. Their nonzero bitwise difference selects four of the eight possible u vectors, and the omitted zero vector is never selected. Removing one probe leaves at least three disagreements. With all seven and possible reversal, complementing just one of two different positions' answer strings changes their distance from four to three. A position and its own complement differ everywhere. Thus in either error-tolerant design at most one ideal string is within one flipped answer of the observed sequence. Select that string and read off the position.

**Why adapting cannot beat the table.** Pad an early declaration with arbitrary further questions up to the claimed worst-case t. For a fixed position and polarity there are t+1 possible answer transcripts when one lie is allowed. The no-lie case and the t choices of lie location are distinct even for adaptive questions. At their first differing report the histories and chosen query still agree.

Transcripts for distinct positions must be disjoint. When reversal is unknown, the same position with opposite polarities also gives disjoint transcripts for t ≥ 3. To produce an identical transcript those two worlds would need a total of t false reports between them, exceeding their combined budget of two. At least three probes are needed even in the truthful case.

- For reversal alone, 16 position–polarity pairs need 16 leaves.
- For one false reading alone, five probes leave 32 transcripts for 8 × 6 = 48 possibilities.
- For both faults, six probes leave 64 transcripts for 16 × 7 = 112 possibilities. Seven probes give exactly 128 transcripts for 16 × 8 = 128 possibilities.

The last design uses every possible transcript. A second false reading can silently give the wrong answer. The proof concerns an adversarial bound on the **total** errors. A small average error rate, permanently blocked aperture, systematic misalignment or a reader that changes polarity midway defines a different problem. For the general adversarial setting see [Ellis, Ponomarenko and Yan on the one-lie Rényi–Ulam game](https://vadim.sdsu.edu/epy-els-revised.pdf).

## Other physical questions and their answer limits

### Balance comparison and counterfeit weights

Assume one of N otherwise equal tokens is heavier or lighter by a detectable amount. The player must identify both the token and the sign. Each comparison places equal numbers on an ideal two-pan balance and reports only left heavy, right heavy or level. There is no known genuine reference token. [C. A. B. Smith's counterfeit coin paper](https://doi.org/10.2307/3608991) considers the related version where all tokens might be genuine.

For N = 12, the following three preset comparisons work.

| Comparison | Left pan | Right pan |
|---|---|---|
| 1 | 1, 7, 10, 12 | 4, 6, 9, 11 |
| 2 | 2, 8, 10, 11 | 4, 5, 7, 12 |
| 3 | 3, 9, 11, 12 | 5, 6, 8, 10 |

Record each token's three placements as +1 for left, −1 for right and 0 for absent. The columns are nonzero and distinct even up to sign. A heavy token yields its column and a light one its negative. Two weighings have only nine transcripts for 24 possibilities.

For N = 13, 26 possibilities fit numerically into 27 transcripts. **Three comparisons are still impossible.** If the first uses k tokens per pan, either tilted result leaves 2k possibilities and a level result leaves 2(13−2k). Each must be at most nine. This requires k ≤ 4 and k ≥ 5 simultaneously. The physical constraint on the first question defeats the raw information bound.

### Group tests and multiple obstructions

In a row of hidden stops, a rigid comb can ask whether **any** selected stop protrudes. This is a pooled yes/no test in the sense of [Dorfman's group testing work](https://jhanley.biostat.mcgill.ca/bios601/Likelihood/Dorfman1943PooledTests.pdf). The comb must return one result, without revealing which finger contacted a stop, the number of contacts or the order in which contacts occurred.

For a preset test list, each position has a binary column. The answer for a set of protruding stops is the bitwise inclusive OR of their columns. Exact identification is possible precisely when all allowed sets have distinct ORs. For example, single-stop signatures 100, 010 and 110 identify individual stops. A pair under the first two produces the same result as the third alone. With up to d stops among n positions, there are Σᵢ₌₀…d C(n,i) possible sets, counting the empty set. This is a leaf bound, and the column test checks a specific design. A comb that counts contacts is a different sensor.

### Aggregate pattern feedback

An ordered probe and a hidden arrangement both have length m over a common alphabet. Repeated symbols are allowed. The reader returns two counts, the number E of exact position matches and the number W of additional symbols matched elsewhere. Each item may be used only once. If nₛ(a) and nᵩ(a) are the two counts of symbol a, then

    W = Σₐ min(nₛ(a), nᵩ(a)) − E.

This is the aggregate feedback studied in [Knuth's deductive search paper](https://www.cs.uni.edu/~wallingf/teaching/cs3530/resources/knuth-mastermind.pdf). The possible count pairs satisfy E+W ≤ m, and (m−1,1) is impossible because the one remaining mismatch cannot match itself elsewhere. The resulting upper bound on outcomes is (m+1)(m+2)/2 − 1 for m ≥ 1. A particular alphabet or probe can realize fewer. For instance, a probe consisting of just one repeated symbol always gives W = 0.

A physical reader could report the number of seated plungers and separately compare the inventories of the symbols. If it exposes individual locations, even a perfect implementation of the two counts understates the available evidence. Distinguish free declaration after deduction from requiring one last correct insertion.

## Evidence to keep when discovering puzzles

For each proposed reader, record its legal experiments, promised secrets, exact answer table, permitted faults and costs. Include enough information to replay every winning branch. For a lower bound keep a counting argument, a forced bad split, an indistinguishable pair or an exhaustive check of the smaller decision trees. Any claim of an optimum needs both halves.

Compare changes to **one** assumption at a time. On the eight-position plate, separated windows break an ambiguity that no sequence of half-circle probes can resolve. In a physical trial, blind the player to incidental cues and repeat the same query at multiple positions and orientations. A successful solution using unmodeled sound, tilt or play is evidence to revise the answer table.

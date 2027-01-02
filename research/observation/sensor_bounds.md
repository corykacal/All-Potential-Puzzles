# How much must a passive puzzle sensor say?

Consider three outward routes and three return routes. Return by the route you took out. Can a hidden referee judge every trip from one binary signal in each direction? No. Two of the outward routes must look the same. Coming back along the first of those two routes wins in one case and loses in the other. The [three-way Matchgate regression](../../lab/test_sensors.py) checks this example.

This is a small contrast with [Counterweight](../puzzles/overlays.md), where a carefully chosen bit suffices on each crossing. The number of possible **verdicts** in both games is two. The useful number of **reports** depends on when the decision is due, what a sensor can distinguish and what the referee can remember.

| Experiment | Sharp result | What is fixed |
|---|---|---|
| [Matchgate](#matchgate) with n routes | \(k^d\ge n\) | d independent sites per direction, k possible reports per site |
| [Switchboard](#switchboard) with q mission states | Up to \(q^q\) distinct reports are necessary and sufficient in the worst case | One fixed mission effect per hidden site |
| [A cover with two openings](#a-cover-with-two-openings) | Any n reports can be necessary with just two mission states | The same physical site can stand for different events |
| [Echo](#echo) with n settings | \(n\le M\min(k^d,M-1)\) | M states of scorer memory, d delayed readings |
| [Late Address](#late-address-with-a-hidden-capture) with a hidden capture | Exactly \(2^n\) scorer states fall to two with a one-bit marker | Acyclic world of 3n states, all plays terminate |

The devices below are mathematical designs with physical test protocols. No secrecy, print tolerance, human reading accuracy or historical priority is assumed.

## What is being counted?

A finite world has initial and terminal states and edges of the form

    source, public symbol, true event, destination, physical site

Every crossing gives a public symbol and one additional report. A passive reader assigns a **fixed** label to each site from a palette of k values. All unmarkable crossings share one baseline value, which marked sites may also use. A blank still occupies one time slot. One report value means zero additional information. Two values use one bit. In general a fixed-length encoding costs \(\lceil\log_2 k\rceil\) bits. Distinct sites can carry identical labels.

A mission is a deterministic automaton with q states, a start, a transition for **every** state and true event, and a set of accepting states. A complete legal play ends with exactly one verdict, pass or fail. The scorer knows the world and mission but sees only the public symbols and reports, in order. It must get every verdict right. Decisions on impossible records are immaterial. A known endpoint or explicit end signal indicates when the verdict is due. All examples below have finite horizons. The general finite-state observation argument also covers finite completed plays of a cyclic world.

Memory M counts the possible internal states of a deterministic streaming scorer between observations, before it emits its final bit. The current public symbol can identify the stage. A stored clock, remembered choice, stack or external note counts toward memory if used. The printed lookup table and number of physical marks are different costs. For instance, the [sensor lab](sensor_lab.md) finds four necessary marked rows on the ten-core Counterweight sheets while still reporting just one bit per crossing.

**Existence test.** For fixed labels, exact scoring is possible if and only if no passing and failing complete plays have identical visible records. Necessity follows because one record receives one answer. For sufficiency retain the set of pairs of world state and mission state consistent with the visible prefix. Start with every allowed start paired with the initial mission state. For each new observation take every matching edge from every retained pair and update the mission on the edge's true event. At the deadline restrict to terminal pairs. On a legal record at least one such pair remains and all give the same answer. This gives at most \(2^{|V|q}\) scorer states for a world with \(|V|\) states.

If the deadline precedes physical termination, use only prefixes that can occur by the deadline and compare the required answers on their permitted completions. An unsettled verdict may be impossible to predict even with full event visibility. In Matchgate the verdict is already fixed when we start the delay clock.

For related methods see [Zhao, Yin and Li on partially observed systems](https://arxiv.org/abs/2205.01392) and [Cassez and Tripakis on dynamic observers](https://arxiv.org/abs/1004.2810). The distinction between a fixed marking and an observer that can change what it reads matters whenever the mechanism revisits a site.

## Matchgate

Use n parallel lanes joining two common chambers. Carry a captive piece from the near chamber to the far chamber by lane i. There release it into a common pocket, then return by an independently chosen lane j. Each ordered pair is possible. The referee hears outward and return, with no lane identity. The piece qualifies exactly when \(i=j\). Charge completed strokes. Incomplete attempts must be excluded by a guide or separately reported. For a simple trial two people can operate the routes and scorer on opposite sides of a folded card.

For a one-reading stroke, use three vertices start, turn and finish. Give each outward edge true event \(O_i\) and each return edge event \(R_j\). One may use the same site in both directions or separate directional sites. On n mission states numbered 1 through n, \(O_i\) sends every state to i. Event \(R_j\) sends j to 1 and everything else to 2. Only 1 accepts. Use n at least two. All transitions are total. Start in 1. For longer strokes put the selecting event at the first crossing of the chosen lane and use identity events thereafter.

**One reading per stroke.** Write \(g(i)\) and \(h(j)\) for the respective reports. Both functions must be injective. If \(g(i)=g(i')\) for different lanes, then \((i,i)\) and \((i',i)\) give the same reports with opposite verdicts. The same argument fixes the outward stroke to show h is injective. Conversely the two labels can be decoded independently and compared. They need not use the same order. Thus \(k\ge n\) exactly.

**Several readings and a deadline.** Give each lane D separately markable stations in each direction, with public direction and station ordinal. After committing to the return lane, the guide forces all remaining readings of that lane. Require the answer by the d-th return reading, with \(1\le d\le D\). The earlier collision proof applies to the complete outward code and the first d return reports. Therefore the exact requirement is

\[
k^d\ge n.
\]

Assign different d-symbol base-k codes to the lanes in each direction, pad unused positions with a constant, and compare. For this construction use directional sites or separate outward and return banks. If a single undirected strip is traversed backward, the first d readings on return are the last d outward readings reversed. Place the code there and decode in the corresponding order. For n = 8 the smallest palette has eight report values if the verdict is due at the first return reading, three by the second, or two by the third. Repeating **one** static site d times leaves only k possible constant words. Additional time helps only when it brings additional distinctions.

**Memory.** At the turn the scorer needs at least n states. Two merged outward histories could be followed by the same return with opposite verdicts. With directional codes, n states also suffice throughout. Use the digits of \(i-1\) least significant first with public position numbers. During the outward stroke remember the prefix, with at most n possibilities. On each return digit check the least significant remaining digit, reject on mismatch, then discard it. After t successful checks at most \(\lceil n/k^t\rceil\) possible remainders remain. For \(t\ge1\) these plus one mismatch state fit in n. Reuse state names at the different public phases.

The [Lean proof](sensors_lean.md#what-the-two-selectors-must-reveal) checks injectivity and the intermediate memory lower bound, including the generalization from equality to a Boolean table. The palette bound at the chosen deadline holds even if the scorer has every earlier signal available for replay. Storing the transcript spends memory. A [movable threshold reader](../travel/adaptive_reader.md) changes the question between presses and can judge 16 routes with six single-bit presses.

## Switchboard

Does a fixed mission-state count bound the palette? The answer depends on the relationship between a site and an event.

**Fixed effects.** Suppose that a site always applies one particular transformation of the q mission states. Also allow public steps whose effects are already determined by the public symbol alone, distinguishable as public steps. Then \(q^q\) additional report values always suffice. Use the transformation itself as the label and update the scorer's current mission state. If an unmarkable class also occurs among the hidden steps, it must have one common effect under this hypothesis. Give that effect the baseline label. The bound counts possible functions of a finite set, a standard idea in [syntactic complexity](https://arxiv.org/abs/1302.3906). Here the issue is how many meanings a single physical crossing can force the scorer to distinguish.

**Attainment in three events.** Use q at least two.

1. A public selector sets the mission state to any i.
2. A concealed stroke passes a site indexed by an arbitrary function \(f:\{1,\ldots,q\}\to\{1,\ldots,q\}\). This applies f to the state. Every function is available at every i and the public symbol is always the same.
3. A public test j sends state j to 1 and every other state to 2. Only 1 accepts.

If two functions f and g share a label, choose i where they differ, then choose \(j=f(i)\). The complete visible records agree, yet only f passes. This proves the lower bound even with unlimited scorer memory. Conversely, remembering the selected i and applying the reported function uses q scorer states. At the first cut q are necessary by taking the identity function and an appropriate common final test.

For a physical demonstration with \(q=3\), make 27 concealed sliders, each carrying a three-entry table of numbers from 1 to 3, with repetitions allowed. A selector window chooses an entry, the slider supplies the value, and an independent test wheel supplies the target. A keeper checks equality beneath the cover. The scorer sees both public settings and one fixed mark on the slider. The mark must distinguish all 27 tables, at least five bits. A sensor over the selected entry could instead report just its three possible values. That changes which physical location is read.

**Last event versus future tests.** If the hidden stroke itself ends the play, and the input state is known to the scorer, only the subset of states which that stroke sends to acceptance matters. There are at most \(2^q\) such subsets. All are necessary if every subset occurs, by testing an input in the symmetric difference. Use functions sending the subset to 1 and its complement to 2. The later public test in Switchboard increases this worst-case bound to \(q^q\). In Matchgate delay helps because additional signals concern an already committed choice. In Switchboard the later test can select which distinction matters.

**Several public contexts.** If each pair of site and public symbol has a fixed effect but each site can appear under c public symbols, a table of c transformations suffices. Fill undefined entries arbitrarily. The palette bound \(q^{qc}\) is tight. Let the site be any such table, have the public symbol select the transformation at the concealed stroke, and keep the same first and last tests. Two distinct tables disagree at some symbol and input state. The static mark cannot change between symbols. If the site label itself can depend on the symbol, the smaller \(q^q\) bound applies.

## A cover with two openings

A common physical label can have different meanings even at the same public symbol. This removes every palette bound based only on the number of mission states.

Put n numbered slots in a tray. An interchangeable cover exposes any chosen pair \(i<j\). The referee sees which pair was selected. The player drops a captive counter through one of the two slots, concealed from the referee. The static reader reports only the slot's label. The smaller-numbered slot passes. A keeper or a second mark on the cover checks the true result. Both outcomes are legal. The mission has two states. The pair selection leaves them unchanged and the final event sets pass or fail. If desired, announce the two indices in a fixed number of binary places to keep the public alphabet fixed.

Any two slots sharing a mark can be exposed together. Then pass and fail become indistinguishable even though the pair is public. Hence exactly n labels are necessary. The same slot can be the smaller member in one pair and the larger in another, at the very same public symbol “drop”. This is why the fixed-effect hypothesis fails. A reader on the **cover** that reports left or right can solve the game with one bit.

If only some pairs are permitted, form a graph with one vertex per slot and one edge per permitted pair. The minimum palette is exactly its chromatic number. Necessity follows by exposing any monochromatic edge. For sufficiency a proper coloring distinguishes both members of every announced pair. This is the zero-error side-information principle of [Witsenhausen](https://ieeexplore.ieee.org/document/1055607/). It applies directly to a single uncertain crossing. Multiple ambiguous crossings can require joint constraints.

For S freely markable sites and one unmarkable class the general bound is \(S+1\), conditional on solvability. Give every class a distinct value. This observation refines every other static labeling, so any successful labeling can be simulated. The bound is attained by making one of the n slots unmarkable and setting \(S=n-1\). If two opposing verdicts already agree under the fully distinct labeling, no additional colors can help.

## Echo

Can a passive label save scorer memory even when the unmarked puzzle is already scorable? Here is an exact tradeoff.

1. A public dial is set to i among n positions. A hidden follower retains the setting.
2. An independent public dial is set to j. Both public settings disappear from view after their respective events.
3. The follower must return through a guide for i, giving a fixed code of d reports of k possible values each. The ordinal of each reading is public. No report depends on j.

Pass exactly when \(i=j\). The last stroke changes no mission state. The two dial settings can use the same total automaton as Matchgate. The extra stroke instead supplies evidence about the past. For n at least two, the exact condition on scorer memory is

\[
\boxed{n\le M\min(k^d,M-1).}
\]

**Lower bound.** Group the positions i by the scorer state just after the first dial. There are at most M groups. In any group of size r the return codes must be distinct. Otherwise use the same j equal to one of the two colliding positions. This proves \(r\le k^d\).

From that same group, the r possible queries j belonging to it must leave r distinguishable states after the second dial. For two such queries choose a common return from the first queried i. Only one query then passes. If the group omits any position, querying a position outside the group also requires a distinct state, since no return from this group can pass. Thus each proper group has \(r\le M-1\). If there is just one group of all n positions, \(M\ge n\) already implies the displayed inequality. Otherwise sum the proper-group bound over the groups.

**Construction.** Divide the positions into at most M groups of size at most \(\min(k^d,M-1)\). Remember only the group of i. On seeing j enter a mismatch state if it is outside that group. Otherwise remember j's number **within** the group. Use the same list of codes in every group. Check each return digit against the expected local number, retaining it until the final reading or switching permanently to mismatch. At most M states suffice throughout. Public stage labels allow the same memory to mean different things at different stages.

| n = 16 | Available return codes | Minimum M | Example grouping |
|---|---:|---:|---|
| No additional signal | 1 | 16 | Sixteen singletons |
| One binary reading | 2 | 8 | Eight pairs |
| Two binary readings | 4 | 5 | Four groups of four plus room for mismatch after the query |
| Full return identity | 16 | 5 | The same four groups suffice |

Unlimited return bandwidth still leaves \(M(M-1)\ge n\). A scorer deciding **before** the guided return needs n states after the first dial. The return is only useful if waiting is admissible. A visible setting that remains on the table is an external memory aid and changes the experiment.

**Play six positions with three spaces.** Give a keeper two decks of six numbered cards. Print one dot on the backs of odd cards in the first deck and two dots on the backs of even ones. The keeper shows a first card face up, hides it, shows an independent second card, hides that, then reveals only the back of the first card. Decide whether the faces matched. To test the memory limit, use a pointer with three positions and hand it to a fresh scorer after each reveal. No other message passes between scorers.

| Pointer | After the first face | After the second face |
|---|---|---|
| 1 | Face 1 or 2 | Need one dot |
| 2 | Face 3 or 4 | Need two dots |
| 3 | Face 5 or 6 | Already a mismatch |

The second scorer checks membership in the indicated pair, then sets the pointer to the required dot count or mismatch. The last scorer compares it with the card back. For example, first face 4 and second face 3 give pointers 2 then 1. The two dots on card 4 reject the match. Test all 36 pairs. Two spaces cannot work because \(2\min(2,1)<6\). With blank backs even three spaces fail.

**Independent small check.** For n from 2 through 6, enumerate all pairs of set partitions of the positions, one for the first memory and one for the return labels. This gives 44,167 pairs before the palette restriction. For each memory class and query j, form a partial answer table indexed by return label. Reject a pair if one table requires both answers in a cell. This leaves 16,409 pairs. Form a graph on the distinct tables, joining two if they conflict on a common defined cell. A color class can share a single state after the query exactly when the tables within it agree on every defined overlap. Try successively larger color counts by exhaustive assignment. Minimize the larger of the first partition size and required color count over return partitions with at most k parts. The results agreed with the formula for every \(1\le k\le n\) at d = 1. This in-memory enumeration checks a different formulation from the grouping proof.

## Late Address with a hidden capture

The [earlier strip experiment](../background/universal_limits.md#late-address-a-tactile-strip-that-must-be-remembered) asks the player to remember a tactile word. We can give a finite acyclic mechanism whose verifier has only two mission states and whose scorer must remember n bits. This separates an exponential memory requirement from any use of infinite runs.

Read between one and n freely chosen binary symbols until a hidden pawl captures the current symbol. It must capture by the n-th symbol. Then read another r freely chosen symbols, \(0\le r<n\). The mechanism now emits r identical backward clicks and an end signal. The outward symbols look the same before and after capture. The backward clicks reveal no values. The captured bit is the verdict. A physical model could use a covered strip with a private stop at the capture point and a return stroke that counts the remaining positions. It must suppress any tactile or timing clue at capture.

A world of exactly 3n states implements this rule.

- n states indicate how many ordinary symbols precede capture. Each reading can continue to the next state or capture, with capture forced at the last.
- n states count the symbols since capture from zero through \(n-1\). Stop at any such count, or continue if below the maximum.
- For a positive count the first backward click enters the return chain at the count minus one. Its \(n-1\) states count down through zero. From either zero-count state emit end to the single terminal state.

The mission sets its bit on capture and ignores all other events. Every play terminates within \(3n-1\) events. The public alphabet has just four symbols, zero, one, backward click and end.

**No marker.** After any n-bit public word x the capture could have been at any of its positions, with the outward reading just completed. For two different words choose a differing position i. The same \(n-i\) backward clicks and end test that bit on either word. Thus all \(2^n\) words need different scorer states. A shift register of n bits suffices. Append each data bit, discarding the oldest. Each click discards the newest remaining bit and pads on the old side. At end report the newest remaining bit. This is a finite version of the [one-way INDEX lower bound](https://theory.stanford.edu/~tim/w15/l/w15.pdf#page=33).

**One marker.** Flag just the capture event with an extra bit. The scorer now stores the public data bit seen at that instant and ignores subsequent data. Two states suffice and are necessary since two captures giving different verdicts can have the same final end signal. Without the flag one cannot infer the capture time until the backward clicks. The extra information is the **time of a single event**.

**Reproduction.** For capture position \(a=1,\ldots,n\) and return count \(r=0,\ldots,n-1\), enumerate all bit strings of length \(a+r\). Append r clicks and the end signal. Each completed public record determines a from the difference between its data length and its click count. The number of different records is therefore

\[
\sum_{a=1}^n\sum_{r=0}^{n-1}2^{a+r}=2(2^n-1)^2.
\]

An in-memory check at n from 1 through 8 compared both scorers with the actual captured bit on all 172,736 records. There were no disagreements. For n = 8 the longest play has 23 events. The 24-state mechanism then requires 256 scorer states without the marker and two with it.

## Testing an actual reader

Keep the directed crossing log separate from the signals sent to the scorer. Write down which sites are physically identical under a sheet change, reversal or repeated pass. Try two complete plays with opposite verdicts that use the same reports. If the question concerns an early commitment, align the prefixes only up to the deadline. If a smaller memory is claimed, find histories reaching the same scorer state and append a common observation suffix that forces opposite answers.

A physical trial should also test for missing or doubled pulses, sounds at the hidden capture, a cover that exposes the return lane early, or public controls that continue to display past inputs. Each changes the available observations. None of the zero-error formulas prices fabrication, reliability under noise or subjective puzzle difficulty.

# Index rows for one_knob

## index/theorems.md

### one_knob
- status: lean [M T]
- where: proofs/OneKnob.lean `one_knob`, `every_puzzle`, `knob_plays_finite`; research/motion/one_knob.md
- says: Two-place snapping parts joined in pairs by springs and driven by one knob can do exactly what finite mechanisms can do. Every finite puzzle with N positions, also with one-way moves, is such a machine with at most 3N(N+2) parts and the same number of moves.
- limits: Ideal forces, instant snaps, no solids. Hidden parts are used. The machine of the proof has a spring between every two parts and needs forces that are exact to one part in 200(N+2)^2+200. The knob pushes some parts the other way. The number of parts is an upper bound.
- for: M T
- needs: Motion

### loud_knob
- status: lean [M limit]
- where: proofs/OneKnob.lean `loud_knob`; research/motion/one_knob.md
- says: If every snap changes what is seen and every notch has one outcome, one knob plays exactly the finite puzzles in which no position has more than two moves and every position leads to one with at most one move. Six parts for each position are enough.
- limits: As one_knob.
- for: M limit
- needs: Motion

### knob_memory
- status: lean [limit]
- where: proofs/OneKnob.lean `return_point`, `ends_decide`, `no_counting`, `occurs_iff`, `all_occur_iff`, `chain_occurs_iff`; research/motion/one_knob.md
- says: If snapping parts only help each other, going back to a turning point brings back the whole pose, and strokes can't be counted. Independent parts show a pose exactly when with every part that is up all easier parts are up. All 2^n poses come up exactly for strictly nested thresholds.
- limits: The knob pushes all parts the same way.
- for: limit example
- needs: Motion

### stroke_counter
- status: lean [example]
- where: proofs/OneKnob.lean `stroke_counter`, `no_double`; research/motion/one_knob.md
- says: At most 6m snapping parts on springs count full strokes of one knob modulo m.
- limits: Not the least number. Full strokes only.
- for: example T
- needs: Motion

## index/lean.csv

OneKnob,one_knob every_puzzle loud_knob stroke_counter return_point no_counting occurs_iff all_occur_iff chain_occurs_iff,"Two-place snapping parts joined in pairs by springs under one knob can do exactly what finite mechanisms can do; every finite puzzle with N positions needs at most 3N(N+2) parts; without hidden snaps exactly the puzzles with at most two moves at each position and a position with at most one move in reach; 6m parts count strokes modulo m; parts that only help each other return with the knob and cannot count; which poses independent parts can show",Motion,M T limit

## index/known.md

### return_point_memory
- cite: Sethna, Dahmen, Kartha, Krumhansl, Roberts, Shore, Hysteresis and hierarchies, https://arxiv.org/abs/cond-mat/9210018
- says: Snapping parts that only help each other under one input come back to the same state when the input comes back to a turning point.
- read: secondary
- gives: A limit for every machine with one knob and helping parts.
- use: To make one knob remember strokes, let some part hinder another one.
- for: limit
- where: research/motion/one_knob.md

### preisach_poses
- cite: Terzi, Mungan, State transition graph of the Preisach model and the role of return-point memory, https://arxiv.org/abs/2001.08486
- says: The number of states of the main loop of independent parts equals the number of increasing subsequences of the permutation that compares the two orders of the thresholds.
- read: abstract and quoted passages, through a digest
- gives: The count that belongs to `occurs_iff`.
- use: Choose thresholds for a wanted number of poses.
- for: example
- where: research/motion/one_knob.md

### stroke_memory
- cite: Meulblok, van Hecke, Transients and multiperiodic responses: a hierarchy of material bits, https://arxiv.org/abs/2505.09517; Keim, Paulsen, https://arxiv.org/abs/2101.01240
- says: Two parts never need more than one stroke to come back. Three parts can need two or three strokes. With mutual links four parts are needed.
- read: passages, through a digest
- gives: The least numbers for small stroke counters when the knob pushes all parts the same way.
- use: The smallest counter of strokes.
- for: example bound
- where: research/motion/one_knob.md

### clocked_symmetric_nets
- cite: Sima, Orponen, On the computational complexity of binary and analog symmetric Hopfield nets, https://doi.org/10.1162/089976600300014791
- says: Symmetric analog networks with an external clock are Turing universal.
- read: abstract, through a digest
- gives: The reason to expect that mutual springs and one knob are enough.
- use: Background only.
- for: M
- where: research/motion/one_knob.md

### snapping_automata
- cite: Liu, Teunisse and others, Controlled pathways and sequential information processing in serially coupled mechanical hysterons (2024), https://pmc.ncbi.nlm.nih.gov/articles/PMC11145188/; Mechanical hysterons with tunable interactions of general sign, https://arxiv.org/abs/2409.07726
- says: Three coupled snapping parts under one input run small finite automata, with pulses of different height as letters. Springs between two such parts can be made helping or hindering.
- read: most of the text, through a digest
- gives: Experiments behind `one_knob`. No claim that every automaton is possible was found in the text that was read.
- use: Real parts for a small machine with one knob.
- for: example
- where: research/motion/one_knob.md

## index/dead_ends.md

### one_part_per_place
- tried: Play a plan for one knob with one snapping part for each place and mutual springs, without go-betweens.
- why: The barrier between neighbors would have to fall at every step of a loop that turns up and down by turns. So no such loop fits.
- where: research/motion/one_knob.md
- instead: one_knob, with a go-between for each step.
- for: M

## research/open_questions.md

| [Least parts for a stroke counter](motion/one_knob.md) | At most 6m snapping parts on springs count strokes modulo m. If the knob pushes all parts the same way, the literature gives three or four parts for m = 2. | (M bound) Let the knob push some parts the other way. List all orders of the thresholds for two and three parts. |

## index/plain_words.md

- snapping part: a part with two places that changes at a higher knob position on the way up than on the way down (hysteron)
- return point memory: going back to the last turning point brings back the whole pose
- go-between: a part that is up only while one place hands over to the next

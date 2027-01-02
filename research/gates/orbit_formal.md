# How much of the gate comparison has Lean checked?

The [five-opening reduction](orbit_gate.md) combines a geometric optimization argument, a decoding argument and a computability argument. These are separate proof obligations. The station runs Lean 4.12 on the listed conclusions, prints their dependencies and rejects unexpected axioms. Run it from the repository root with `python -B lab/check_station.py`. It needs no imported mathematical library.

## An optimum for the entire path

[OrbitPath](../../proofs/OrbitPath.lean) extends the [local estimates](../../proofs/OrbitForce.lean) to a finite path. The station supplies the latter file as a prefix on standard input. Forward and backward sweeps construct a feasible solution of the incoming-message equations, including sinks receiving two messages. The global price difference from the reference solution is bounded below by a quarter of the sum of pose errors in the unscaled local objective. In particular the minimizing variables are unique. The proof identifies the exact change in clipped tests and gives the same reference optimizer for both caps.

These conclusions use scaled integer arithmetic for a path with a specified encoding and divisibility conditions. The scale can grow with path length. The identification of every geometric term with an encoded message, the treatment of all real competitors and the physical interpretation still require the [mathematical argument](orbit_gate.md#equivalence-and-integer-budgets).

## How long is the first successful test?

[OrbitTrace](../../proofs/OrbitTrace.lean) handles passing a signal through occurrences of the five labels. A test can face either direction. The decoding theorem covers all submitted words, even those that depart from the encoding. It takes the forced update with at most one input as a hypothesis. Two-input sinks cannot send a signal onward. The proof also constructs a unique filling for a specified rule at such sinks.

If the shortest passing source string has $m$ letters, the smallest distinguishing odd crossing count under the discount and acceptance laws is
$$
3m+2+\begin{cases}0 & m\text{ odd},\\1 & m\text{ even}.\end{cases}
$$
The full test needs the two boundary visits and three per letter. The extra visit corrects parity when needed. The Lean statements express the result through equivalence of the two bounded searches and also verify repeated decoding. The connection between this abstract update, the path objective and the actual stochastic matrices still uses separate arguments.

## From a strict saving to long runs of different counts

[OrbitTransfer](../../proofs/OrbitTransfer.lean) allows the two costs of each legal word to have their own common positive denominator. There need be no global unit of measurement. It assumes three laws.

* The new cost never exceeds the old cost.
* If the source accepts nothing then the two costs agree everywhere.
* Each accepting input gives a positive rational saving per copy on a legal witness for every positive even number of copies.

Under these assumptions, for every requested starting floor and every requested finite length there is a consecutive interval of integer budgets above that floor throughout which **the very same word** distinguishes the two affordable sets. Take enough copies for the gap to exceed the floor plus the length plus one. Round down the cheaper price and move at least one unit to the right. Since prices are nonnegative we can move the start past the floor and still fit the whole interval inside the gap.

Given finite enumerations covering the affordable sets without repeats, inclusion plus a strict witness forces a strict difference in their sizes. Thus even **eventual equality** of the anonymous integer counts is equivalent to source emptiness. The argument allows arbitrarily long stretches of equality between distinguishing intervals.

## What conditional undecidability covers

The file defines a small register language, its execution rules, a clean input and output convention and decision procedures on the specified family of inputs. It proves composition and transfer from a hard source given a compiler. It also reserves the original input while computing a proposed cutoff. If a terminating bounded checker exists, every computable cutoff then misses a distinguishing instance that agrees throughout its proposed finite test. Separate conclusions cover route length and anonymous integer budgets.

The geometric laws, decoding of actual source programs, compiler implementation, bounded checkers, source hardness and identification of affordable words with connected motion families still require outside arguments. No claim of a single end-to-end Lean proof follows.

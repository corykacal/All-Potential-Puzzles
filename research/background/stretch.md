# What stretching a puzzle does to the cost of an experiment

**Working paper.** Two hidden mechanisms can accept the same fastest solution. A player wants the cheapest *separating* experiment, one that solves a known reference mechanism but fails on the other. Straightening or lengthening a channel changes motion costs. It can also let the player test an opening and come back without committing to a branch. We derive a finite optimization problem valid for arbitrarily large integer stretches.

## Model

A mechanism is a finite undirected graph with levels 0 through H. Each edge joins consecutive levels. Starts and accepting vertices are specified. Commands U and D change height by one with existential choice among matching edges. A word is accepted if some execution ends at an accepting vertex. A synchronous stack moves all factors on each command. A single factor can be an oriented path, read by mapping a word path to it while respecting levels. This connects to the literature on [homomorphisms of oriented paths](https://www.sciencedirect.com/science/article/pii/S0195669804000502). We fix starts, goals and a cost, so consequences for unconstrained homomorphisms need their own checks.

Replace every edge between heights j and j+1 by a fresh chain of wⱼ ≥ 1 edges, using the **same** widths across all competing machines and factors. Old vertices are called stations. Only stations can be goals. Keep a vector of reachable sets of vertices, one per factor or candidate. Accept at a station boundary according to any fixed Boolean function of this vector, for example success on two plates and failure on a third. When a factor has no possible vertex it remains empty. Include the current station level j even if the sets are empty. Use records staying in the overall height range.

## Theorem 1 · finite cost law

Fix the set of bands with width strictly greater than one. There is a finite set of nonnegative integer vectors (a,b) independent of the widths within this region such that the minimum accepted cost is

$$
C(w) = \min_{(a,b)} \big(a\cdot w + 2 b\big)
$$

with infinity for the empty set. Here a counts traversals by band and b counts short probes. One may restrict to vectors whose total number of actions is strictly below the number of reachable augmented observer states. In particular feasibility is constant within the region. The formula has a piecewise linear concave extension and is coordinatewise nondecreasing **within that region**.

**Proof.** Cut any accepted record at every occurrence of a station height. All factors still live must be at old vertices there. Between cuts it enters a single band and either crosses or returns. Interior vertices on every chain have exactly one neighbor each way. A crossing takes at least wⱼ commands and induces exactly the old neighbor-set operator. Moving monotonically realizes the same operator. A return before reaching the opposite station is possible exactly in a widened band. Its effect on a set is intersection with the vertices having a neighbor in that direction. It preserves the original vertex of every surviving run. An immediate step out and back realizes the same filter in two commands.

Construct the observer on the original stations and reachable sets. Add both sorts of transitions with these minimal costs, using a filter only where available. Empty components and nondeterministic choices are handled exactly by the set operators. Each compressed record has an expansion to the same terminal observer state and every original record compresses without increasing length. All costs are positive, so erase cycles of repeated observer states. Finitely many simple paths remain. Each contributes the displayed affine expression. Taking the minimum proves all claims. ∎

**Scope.** A full up/down pair across a width-one band can return to a *different* station. Treating it as a probe can produce false inferences. A lower-bound relaxation may allow those extra filters, provided the final witness is then tested independently. An experiment stops at a common station boundary. A sensor detecting new interior positions or a game ending immediately on a failed prefix has different semantics.

## A test for all scales

Build the observer with full crossings and both filters at every applicable level. For two devices, mark the symmetric difference of their acceptance flags. This finite reachability test decides equality of their successful words **at every simultaneous integer stretch**. Indeed an augmented distinguishing path expands at width two everywhere. Conversely any word distinguishing any stretch compresses to an augmented distinguishing path. In particular it suffices to test one all-doubled layout to certify equality at all scales. This is about the existence of a separating record. Its price still depends on the actual widths.

For a single track T as a source there is a cheaper special test. Read T straight through once, producing its canonical word. If a target accepts that word, one witnessing run defines an endpoint-preserving map from the path into the target. Every successful walk on T composes with the map, including backward steps by reversibility. Subdivide both sides of the map to obtain inclusion for every stretch. Conversely inclusion even at width one implies acceptance of the canonical word. A product of tracks need not have a single covering word with this property.

## Experiment · a switch that is invisible at the optimum

Use height 6. Let the reference be the pair 3251 / 4132 and let the test add 32. Seek a reference success rejected by the test. For uniform width k the common minimum is 30k, while the diagnostic optimum is **34k + 2**. The [independent weighted certificate](../boards/discriminators.md) proves this for arbitrary widths. I obtained the following values separately using Dijkstra on the subset product with a probe filter.

| Uniform width | Common cost | Cheapest separation | Stretching all 36 steps |
|---:|---:|---:|---:|
| 1 | 30 | 36 | 36 |
| 2 | 60 | 70 | 72 |
| 3 | 90 | 104 | 108 |
| 4 | 120 | 138 | 144 |
| 10 | 300 | 342 | 360 |
| 100 | 3,000 | 3,402 | 3,600 |

At k ≥ 2 a witness is U U U D U U D D U D D U U D U U U D D D U D D U U **probe up** D D U U D U U U U. Each ordinary letter traverses a full band. The probe moves just one unit up and immediately back. The experiment saves 2(k−1) beats compared with uniformly stretching every step of the original witness.

## Does scale actually separate more devices?

I compared the ordinary and four-command languages by repeating the [canonical table experiment](behavior.md) with two extra letters for the filters. All tracks here have 2 or 4 turns. At height 5 the triples gave 2,579 classes with either alphabet, and the quadruples 9,898 each. At height 6 the 4,465 pairs gave 3,128 classes each. Since the augmented partition refines the ordinary one, equality of counts proves equality of partitions *on these populations*. The same holds for height 4 triples without straight tracks, at 55 classes. These tests do not establish a general invariance theorem for products.

## A falsifiable extension

Replace 4132 by 4 followed by n copies of 23 followed by 132. For n=1 through 11, a separate search at k=1, 2 and 10,000 gave C = (6n + 38)k + 2 in every case. This is a finite observation. A prospective proof should minimize full crossings with all probes free and then minimize probes at that crossing count. To certify the whole ray k≥2, it suffices to prove the slope lower bound and the value at 2 and exhibit one path attaining both. The case n=0 has its own smaller formula above.

**Update · proved.** The [arbitrary-width proof](../observation/diagnosis.md#exact-cost-for-arbitrary-band-widths) establishes this formula for every n ≥ 1 and k ≥ 1. The first hidden pair fails precisely when a passage between the two boundary heights makes only one complete traversal of the middle band. The nearest place to do this determines the exact price even when all six widths differ.

## Design use

Choose a desired set of actions, collect nondominated cost vectors and solve inequalities for widths where a preferred strategy wins. Remove the width parameters before asking for physical wall thicknesses. A printed line on a guide may make a one-unit probe observable. Geometry alone does not make a human observe exactly those stations or reliably recognize failure of every possible branch. A physical version must specify how outcomes are exposed.

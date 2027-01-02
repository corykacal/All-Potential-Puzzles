# A track that changes the rules without changing the optimum

At height 6, removing track `32` from `32 / 3251 / 4132` preserves the unique shortest direction sequence. It takes **36 beats** to demonstrate the difference, six beyond the optimum. A test that checks only minimum lengths or even every shortest sequence would miss this track's contribution.

## Reproducible census

As in [independent checks](../background/independent_checks.md), expand each string of turns into a unit-step path from 0 to H, with strict interior heights. Use two or four alternating turns. Each beat moves every track one index forward or backward with a common rise or fall. A word records successive heights including the initial zero. Stop at the first H.

Let D be the shortest common length. Let Eᵢ be the shortest length accepted by both other tracks and rejected by track i, or infinity if none exists. Deleting i gives minimum min(D, Eᵢ). Thus all three tracks affect the successful language exactly when every Eᵢ is finite. Among such triples, a deletion preserves the minimum exactly when max Eᵢ ≥ D.

For each unordered triple, search tuples of three sets of possible indices. Begin with three singleton sets containing index zero. For a rise or fall, advance each set to **all** adjacent indices at the requested height. An empty set stays empty. Prune when two sets are empty. At height H, record the first breadth-first distance for each of the four acceptance patterns, then stop expanding that state. Exhaust the graph to establish missing patterns. Sum equal-depth arrivals to count distinct shortest direction words. A single failed choice of index never establishes rejection.

| H | Tracks | Triples | All deletions change language | All shorten D | Some preserve D while all change language |
|---:|---:|---:|---:|---:|---:|
| 4 | 11 | 165 | 67 | 67 | 0 |
| 5 | 37 | 7,770 | 5,661 | 5,661 | 0 |
| 6 | 95 | 138,415 | 120,081 | 120,079 | 2 |
| 7 | 205 | 1,414,910 | 1,316,155 | 1,316,143 | 12 |

The H=6 pass visited 17,047,777 tuples summed over searches. Both exceptions remain if repeated starts are forbidden, or if walks may continue after H. The following four shortest words are each unique.

| Tracks rejecting the word | Beats | Heights |
|---|---:|---|
| None | 30 | `0123234323212323454323212323456` |
| 32 | 36 | `0123234323212323454323212343212323456` |
| 3251 | 18 | `0123234323212323456` |
| 4132 | 20 | `012323454323212323456` |

The first two agree through beat 25. At height 3 the possible zero-based indices are {3}, {3,9,13} and {5,9}. Rising to 4 kills the first set while the others become {8,14} and {4}. The second exceptional triple is `43 / 5143 / 4352`. Reverse each string and replace each height h by 6−h. This also maps the four witness words to their partners. All these witnesses avoid internal returns to either endpoint.

## Stretching the example

The twelve H=7 exceptions are exactly the two H=6 triples with one extra unit inserted into one of the six height bands. Eight have a six-beat delay and four an eight-beat delay. The following argument extends the construction to any positive integer band widths w₀ through w₅. It makes no exhaustiveness claim beyond H=7.

Relabel level j by the sum of widths below j. For the first triple, the exact results are

$$
D=(1,5,15,5,3,1)\cdot w,\qquad E_{32}=D+2(w_1+w_2+1).
$$

For a finite check, keep the original six bands. In addition to full crossings, allow a command that probes one direction and returns. It retains just the current indices having a neighbor in that direction. Every interior point of a stretched band has one neighbor each way. An excursion returning before the next original level has exactly this filtering effect and costs at least two. A complete traversal costs at least the band width. Allow probes even in width-one bands for the lower bound.

The augmented search reaches 285 tuples. Give one band cost one, all other crossings and probes cost zero, and minimize total cost by repeated edge relaxation. Repeat for all six bands. For common acceptance this gives the six coefficients of D. For rejection by `32` alone it gives (1,7,17,5,3,1). A seventh run charging one per full crossing and two per probe gives 36 for that rejection. Adding the six individual minima weighted by wᵢ−1 to 36 proves the stated lower bound.

Stretch the 30-beat word uniformly within each band to attain D. For the 36-beat word stretch all traversals except the rise and return at beats 26 and 27. Climb only **one unit** above the relabeled 3 and return. This already excludes `32`. The probe preserves original indices {9,13} for `3251` and {5} for `4132`. The remaining suffix `212323456` reaches their final indices 16 and 14 in the original numbering. This saves 2(w₃−1) beats over stretching the entire word and attains the bound. The 18- and 20-beat words stretch with coefficients (1,3,9,3,1,1) and (1,3,9,3,3,1), both strictly cheaper than D. Hence the deletion phenomenon persists at every such scale.

# Hidden dials in place of hidden bars

Rule: at least one of k plain switches is on. Hidden parts may run on circles of any length. d(k) is the least number of hidden parts, K(m) the most switches that m parts serve. Straight tracks need ⌈2k/3⌉. **Dials do better: two serve four switches, three serve five and four serve seven. At least k/2 parts are always needed for k ≥ 4.**

| k | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| straight bars | 2 | 3 | 4 | 4 | 5 | 6 |
| with dials, d(k) | 1 | 2 | 3 | 4 (draft lower bound) | 4 | 4, 5 or 6 |

The machines are listed in [hidden_parts_small.py](../lab/hidden_parts_small.py), which lists all poses and confirms exactness in two seconds (**computed**). For seven switches it has one machine of four dials with 5, 5, 5 and 4 places, and one with three dials and a straight bar.

## Model

Each place p of a hidden part has a set D(p) of switches that must be on. The demand of a hidden pose is the union of its D(p). M_Y is the set of legal hidden poses with demand inside Y. The machine is exact if no legal pose has empty demand and M_Y is nonempty and connected for every nonempty Y. Blocking by "on" can be dropped as in [keep one bar in](../../../../research/bars/keep_one_in.md).

## Lemmas

* **L1 (written).** One part on a track that is a graph G serves k switches exactly if the complete graph on k points is a minor of G. A path gives 2, a circle 3. For two parts it must be a minor of the grid on the torus, so k ≤ 7. Reason: the sets M_i are disjoint and connected, and the sets M_ij without M_i and M_j are disjoint for different pairs and join M_i to M_j.
* **L2 (written).** A part *serves* a group g if in some pose of M_g it stands on a place with a demand. For k ≥ 4 no dial serves three disjoint groups g1, g2, g3. Proof: take places p1, p2, p3 and e_i in D(p_i). Take a fourth switch e and a place y of the dial in M_{e}. Then y is no p_i. Say y lies on the arc between p1 and p2 that avoids p3. A path in M for g3 and e takes the dial from p3 to y over p1 or p2, whose demands are not in that set.
* **L3 (written).** So every switch has a host, a dial with a demand in a pose of M_i. A dial hosts at most two. Hence K(m) ≤ 2m for m ≥ 2, and d(k) ≥ k/2 for k ≥ 4.
* **L4 (written sketch).** With a dials, b straight bars and k ≥ 4: 2k ≤ 4a + 3b.
* **L5 (written sketch).** Call a dial with two hosts i, i' *helped* if every path from i to i' in M_ii' has another part on a demand. If U dials with two hosts are not helped, then 2k ≤ 3m + U.
* **L6 (draft).** Six switches with three dials are impossible. All three dials have two hosts, the free places form an arc on each, and the legal free pairs of two dials form a connected set that touches all four sides of its rectangle. Synchronizing paths for two of the pairs gives a curve in the third rectangle that touches all sides and avoids a connected set that also touches all sides. Two such sets meet. A discrete proof is still to be written.

## Searches

SAT with connectivity cuts added when violated, `raw/hidden_dials/sat.py` and `raw/hidden_dials_b/fd.py`. Output is in `t5.out`, `t6.out`, `h7.txt`, `m4.txt`.

* Seven switches, four dials: none for 3,3,3,3 places, 3,3,4,4, 3,3,5,5 and 4,4,4,4. One exists for 5,5,5,4.
* Five switches with two dials of 3 places and a bar of 3, or one dial of 3 and bars 4,4 or 5,5: none.
* Eight switches, five parts: none with at most 4 places in the six demand patterns tried. With 5 places the search ran out of time after 23 minutes.

## Failed routes

* The guess 2k ≤ 3m for k ≥ 6 is **false**, since four dials serve seven switches. Attempts to prove it from "every dial with two direct hosts is served by another part" fail too. Counterexamples: dial 0,1,-,- with c = 2,-,-,- and d = -,2,-,2 for k = 3, and another at k = 4, m = 3.
* An arrow chain with an on place at both ends of a track: a part before the first "on" part must stand at R and then cannot reach an on place at the other end.

## Next

Decide whether five parts serve eight switches with 5 or 6 places each. Guess to test: K(m) = ⌊3m/2⌋ + 1 for m ≥ 2. It fits K(2) = 4, K(3) = 5 and K(4) ≥ 7. Then write L6 and look for a general family.

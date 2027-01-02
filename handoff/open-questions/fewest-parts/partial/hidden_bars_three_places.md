# Hidden bars with three places

Rule: at least one of k plain switches is on. Every hidden bar has at most three places. h(k) is the least number of hidden bars. With longer tracks ⌈2k/3⌉ suffice.

| k | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| h(k) | 2 | 4 | 6 | 7 | 8 or 9 | 9 or 10 |

**For large k the ratio h(k)/k tends to 1, since h(k) ≤ k + O(√k), and h(k) ≥ k + 1 for k ≥ 5.** The upper bound for large k is a draft. The machines for 6, 7 and 8 switches are in [hidden_parts_small.py](../lab/hidden_parts_small.py), which confirms them by listing all poses (**computed**). It also has a machine for eight switches with eight bars of three places and one of four.

The model with demands is that of [hidden dials](hidden_dials.md#model).

## Lemmas (written)

deg(i) is the number of hidden bars with a place that demands switch i. A bar with two places can be eliminated, see [arrows that cannot all be wrong](../../../../research/bars/or_bars.md), so in a least machine every bar has three usable places.

* **L1.** h(k−1) ≤ h(k) − deg(i) for k ≥ 3. Keep i off. Every bar with a place that demands i loses a place. If it loses an end, two places stay and the bar is eliminated. If it loses only the middle, the positions for all switches but i stay on one side, so one place stays.
* **L2.** Let k ≥ 3 and deg(i) = 1 for all i. Then no bar demands two switches. Proof: let b demand i and j. M_i has b at a place demanding {i}, M_j at a place demanding {j}. Take a third switch l. If b demands l too, the middle one of the three places separates M_Y for Y = all but that switch. Otherwise M_l has b at a place q without demand, which lies between the other two. M_ij joins M_i to M_j, so b passes q, and there nobody demands i or j. The demand is empty, which is impossible.
* **L3 (gluing).** h(k1 + k2 − 2) ≤ h(k1) + h(k2). A hidden bar with two places splits the rule in two and is then eliminated. So h(k) ≤ h(k−1) + 2.
* **Theorem.** h(k) = min(h(k−1) + 2, v(k)) for k ≥ 4. Here v(k) ≥ k is the least number of bars when every switch has its own bar and is demanded only there. So v(k) is k plus the hidden three-place bars needed behind k visible bars with at most two off places each. Hence h(3) = 2 and h(4) = 4 by hand. h(5) = 6 uses the finite search for five bars with two off places in the same note. That search also gives h(k) ≥ k + 1 for k ≥ 5.

## Computed

SAT with connectivity cuts, `raw/hidden_three/vis4.py` and `symm.py`. Output is in `batch1.txt` and `w*.txt`. Six own bars and one more bar suffice. The search for seven own bars and one more bar ran out of time, so h(7) = 8 or 9. Direct searches agree that h(4) > 3, h(5) > 4 and h(6) > 4. A useful extra condition is that for all y ≠ z there is a legal position with only y at its on place and z at its top off place.

## Partial work: k + O(√k) hidden bars (draft)

The guess h(k) = 2k − 4 holds for k = 3, 4, 5 and **fails from k = 6 on**.

*First construction.* Take a graph with sides C and L and colored edges. Color i is a star with center c_i and a set S_i of at least two leaves. There are two tokens A and B and a flag. Each token has an up/down bar for every point of C and of L. Inside a token, up c and up x collide when cx is no edge. The flag names a token for which some c and some x are up. Switch i has one bar with places near, far and N. Near collides with up c_i, far collides with up x for x in S_i, and N needs switch i. All two-place bars are then eliminated. The number of hidden bars is at most k + 4(|C| + |L|) − 8. If G has no cycle of length four, every setting stays connected. [hidden_three_tokens.py](../lab/hidden_three_tokens.py) builds the machine. It passed the full test for (switches, hidden bars) = (2,14), (3,19) and (4,20) (**computed**). For a projective plane with lines of 32 points it would give 15,888 switches with 23,824 hidden bars.

*Second construction.* The switches are the points i = (x, y) of a q × q grid with sums modulo q, so k = q². There are three classes of lines, v_1 = x, v_2 = y and v_3 = x + y, and six registers U_1, U_2, U_3, T_1, T_2, T_3 with q up/down bars each. The bar of switch i has near, which collides with up U_a(v_a(i)), far, which collides with up T_b(v_b(i)), and N, which needs switch i. The only other rule is that there are a ≠ b with U_a and T_b both not empty. Then U_a(v) and T_b(w) up with a ≠ b jam exactly the one switch on both lines. To go from i to i', choose two classes in which they differ, raise the new pair, then lower the old one. The count is h(q²) ≤ q² + 6h(q+1) + 16. At the level of these rules the machine is exact for q = 2 and q = 3, that is for 4 and 9 switches (**computed**, `raw/hidden_three_b/net.cpp`). With only two classes of lines it falls apart. The full machine with three-place bars was not built.

*Lower bound idea.* With z helper bars beyond the own bars, k = O(z³) by dominators of the implication graph, so h(k) ≥ k + c·k^(1/3). One would like the square root. Only sketched.

## Next

Decide h(7): do seven own bars and one more bar suffice? Then write the second construction with proof, and try the same net for [off positions](off_positions.md).

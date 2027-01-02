# Can pointed cost two force unpointed cost four?

Open. No example was found and no proof. What follows belongs to [fork_bound](../../../../research/spaces/fork_bound.md). Write r(P) for the pointed cost: the least k such that k linear extensions of P intersect in an order that keeps every old interval. The unpointed cost u(P) is the least dimension that works for every diagram of nonempty complexes. Then r(P) ≤ u(P) ≤ dim P, so an example needs r(P) = 2 and dim P ≥ 4. Its minima cannot all be bounded above in pairs.

*Constant test.* Give each new arrow x → y a minimal stage c(x, y) ≤ y. For x < z < y with x → y new, ask c(x,y) = c(z,y) if z → y is new and c(x,y) = c(x,z) if z → y is old. An order with such constants extends every diagram. So it is enough to find a third list L for the two lists of a plane order Q.

## Written

* **A single fork never forces the fourth list.** Let Q be a plane order that keeps intervals. List the stages of P greedily, always the available stage with the greatest first coordinate. In the intersection with Q, every surviving new arrow x → y has an ancestor w ≤ y that lies up and to the left of x. Proof: when x was taken, some w ≤ y was available and not taken, so w₁ < x₁. If w₂ ≤ x₂, then x would lie in an old interval and x → y would be old. Consequence: if x → y⁻ and x → y⁺ both survive and y⁻, y⁺ ≤ z, both arrivals share an ancestor, so their images at z meet.
* **Lemma.** If m₀ < m in Q are both minimal in P and y ≥ m₀ in P, then y is not above m in Q.

## Computed

* The constant test by SAT reproduces the twelve-stage order: dimension 3, pointed cost 2, test fails with two lists and passes with three.
* About 10,500 random and annealed plane orders with 12 to 23 stages all have dim P ≤ 3, so random search is too weak. One needs an order with a core of dimension four.
* On all 213 annealed planes with 20 stages a third list exists for the given Q. This suggests a stronger guess: **every plane Q has a third list** (unchecked beyond that).

## Failed recipe

"Use the last start of y left of x, otherwise the first start of y" as constants worked on 10,000 random planes with 8 to 22 stages and on all annealed ones. An 11-stage plane made by hand gives a cycle (`raw/fork_bound_b/cx1.py`). A third list still exists there.

## Next

Test the guess "every plane has a third list" on planes whose order P has dimension four. Either it breaks, which gives the example, or the recipe needs a second rule for the 11-stage plane.

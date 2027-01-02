# When an algorithm becomes a fit test

Give each left piece a row of teeth. Give each right piece an opposing row. A pair seats in a registered jig if the sum of the two heights in every lane clears the available gap. The jig can answer a Boolean question about the two pieces without a sensor, direction rule, route history or price tally.

**How many lanes are necessary for a given table of allowed pairs?** The answer depends sharply on what the jig can distinguish. This note derives the exact reduction for independent bounded errors, including a discrete manufacturing grid. It gives a way to choose between two physical implementations of the same algorithm.

## A seven-pair experiment

Use a nominal gap of 41 units. The left profiles are all six orders of $(1,17,33)$ and the single profile $(17,17,17)$. Give each left piece one partner whose tooth heights are 34 minus the corresponding left heights. Do not swap the roles of the two sides.

* A correct pair sums to 34 in every lane. Even if all teeth are one sixth too tall and the gap is 1% too small, $34(7/6)<41(0.99)$.
* Two distinct left profiles have the same total, so one exceeds the other somewhere by at least 16. A wrong partner therefore creates a sum of at least 50. Even if the teeth shrink by a sixth and the gap grows by 1%, $50(5/6)>41(1.01)$.

This gives seven exclusive pairings with three contact lanes. Under these errors **two lanes can support only three pairs**, even with arbitrary real heights. The eighth pair needs a fourth lane. The unit can be rescaled. Equal nominal units do not imply that a particular printer or material achieves the specified independent bounds.

~~~console
python -B lab/comb_fit.py --matched 7 --tooth-error 1/6 --gap-error 1/100 --ticks 41
python -B lab/comb_fit.py 110 011 101 --tooth-error 1/5
~~~

The [offline compiler](../../lab/comb_fit.py) emits left and right profiles in mating order, with the first lane of one touching the first lane of the other. Choose the reflection of the part in its own drawing accordingly. Integer mode uses ticks. Otherwise lengths are exact fractions of the gap. These are contact dimensions, not printable solids.

## Which pairings are representable?

Take a Boolean table $M$ with at least one desired partner in each row and column. All pieces on one side share their registration and use the same lane set. Their heights are positive. At seating, lane $h$ compares left height $a_{ih}$ and right height $b_{jh}$ against the gap. Assume captured parallel approach, rigid teeth, no lateral slip, one registration and no rotation. The rest of the shape clears throughout the insertion. These hypotheses make the final position the tightest point in the approach.

A robust fit has strictly positive slack at every allowed perturbation. A robust rejection needs a strictly positive interference in some lane. Exact contact without slack is uncertified. Let the relative tooth error be at most $\rho$ and the gap error at most $\eta$, independently, with each in $[0,1)$. Normalize by the nominal gap. Put

$$L=\frac{1-\eta}{1+\rho},\qquad U=\frac{1+\eta}{1-\rho},\qquad \delta=U-L.$$

A desired pair must have $a_{ih}+b_{jh}<L$ in all lanes. An undesired pair needs $a_{ih}+b_{jh}>U$ in at least one. Necessity follows by taking all teeth high and the gap low for desired pairs, and the opposite extreme for undesired pairs. Those same inequalities suffice for every intermediate perturbation.

### Exact reduction to bounded Ferrers dimension

A Ferrers supertable of $M$ preserves every one, can add other ones, and has its row neighborhoods nested by inclusion. Its height is the number of distinct nonempty row neighborhoods. The **minimum lane count** is the least number of such supertables whose intersection is $M$, with each height at most

$$R=\left\lceil L/\delta\right\rceil$$

when $\delta>0$. At zero error there is no height restriction. The complete table needs no tests. At $R=1$ only that table works. This is a bounded version of the classical Ferrers dimension of a relation.

**From physical lanes to supertables.** In one lane each $a_i$ is in $(0,L)$ because it has a partner. Round it down to $x_i=\delta\lfloor a_i/\delta\rfloor$. Put a one where $x_i+b_j<L$. Every desired pair survives, and every rejection witnessed by $a_i+b_j>U$ still fails since $x_i>a_i-\delta$. Rounding can settle a gray pair either way. The neighborhoods are nested and there are at most $R$ bins. At zero error take $x_i=a_i$. The intersection is exactly $M$.

**From supertables to physical lanes.** Order one supertable's $r$ distinct neighborhoods from largest to smallest, indexed from zero. Let $i$ denote a row's rank and $j$ the last rank containing a given column. The entry is one exactly for $i\le j$. Choose

$$\epsilon=\frac{L-(r-1)\delta}{2r+1},\quad s=\delta+2\epsilon,\quad a_i=\epsilon+is,\quad b_j=\epsilon+(r-1-j)s.$$

The definition of $R$ gives $\epsilon>0$. Desired sums are at most $L-\epsilon$. Rejected sums are at least $U+\epsilon$. One such contact lane for each supertable realizes the intersection. ∎

### Positive integer teeth

Let the nominal gap span $N$ ticks. The largest allowed sum for an intended fit and smallest rejecting sum are

$$\ell=\lceil NL\rceil-1,\qquad u=\lfloor NU\rfloor+1,\qquad D=u-\ell.$$

A nonempty lane needs $\ell\ge2$. Otherwise no positive pair can fit. For $\ell\ge2$ replace the continuous height bound by

$$R_N=1+\left\lfloor\frac{\ell-2}{D}\right\rfloor.$$

Indeed each left tooth is in $[1,\ell-1]$. Group consecutive heights in bins of $D$ integers starting at 1. Rounding to the bin minimum keeps any sum of at least $u$ strictly above $\ell$. Conversely take $a_i=1+iD$ and $b_j=\ell-1-jD$. This gives positive integer teeth at all permitted ranks and achieves the two bounds. Designing on the grid is necessary because rounding a continuous solution afterward can change its relation.

## Why seven is exact

[CombFit.grid_iff and CombFit.exclusive](../../proofs/CombFit.lean) check the two-way discrete comparison theorem and its specialization to incomparable vectors in Lean. The continuous normalization, the product-of-chains theorem and hardware assumptions remain separate.

Consider the equality table on $n$ labels. Each left profile in the reduced representation has a vector of ranks in $\{0,\dots,R-1\}^d$ for $d$ lanes. No distinct vectors can satisfy $v_i\le v_j$ coordinatewise, since the right partner for $j$ would also admit $i$. Conversely any antichain of vectors works by taking each right threshold vector equal to its partner's left vector. Thus the capacity of $d$ lanes is the largest coefficient of

$$(1+z+\dots+z^{R-1})^d.$$

To see optimality, the [de Bruijn–Tengbergen–Kruyswijk symmetric chain decomposition](https://www.math.iitb.ac.in/~mks/papers/lbtk.pdf) partitions the product of chains into chains each meeting the middle rank once. Any antichain uses at most one element from each. The middle rank itself is an antichain. Different lane precisions give the analogous product with each lane's own $R_h$.

For the opening example the continuous and grid bounds both give three levels. The middle coefficients for two, three and four lanes are 3, 7 and 19. The seven listed profiles are the entire three-lane middle rank.

## Reversing the preferred implementation

For $n\ge3$ compare the same two algorithms in two different physical interfaces. Assume zero error here. Measure the number of middle rooms in the [reversible price model](../travel/price_tolerance.md) and the number of independently tested contacts in the static fit model. These are distinct resources, not a claim about volume.

| Accepted pair | Middle rooms for priced routes | Contact lanes for static fit |
|---|---:|---:|
| Equal labels | $n$ | 2 |
| Unequal labels | 2 | $n$ |

Two different diagonal ones cannot share a Ferrers part of an identity table because their neighborhoods are incomparable. Singleton parts suffice. For inequality, the two strict orders partition all ones into nested parts. One part is impossible because distinct full neighborhoods are incomparable.

For static equality the increasing and decreasing orders intersect in equality. One lane cannot separate two labels in both directions. Conversely a static test for inequality can reject at most one diagonal pair. Rejecting two would leave crossed ones and incomparable rows. One lane per forbidden diagonal suffices.

The asymmetry comes from the physical decision rule. The route designer supplies a unique witness by choosing a room. A seated object must pass every contact simultaneously. More formally, complementing the supertables gives a **cover** of forbidden pairs. The moving puzzle needs a **partition** of accepted pairs. Overlap is harmless in the former and would duplicate a submission in the latter. At finite error the two height budgets also differ. Choosing the physical rule before examining the table can incur an unbounded penalty in the number of local tests within that interface.

## Search and independent checks

The solver enumerates weak orders on the left pieces using all available ranks up to the height bound. For a given order, take each column's last required rank as its threshold. Larger thresholds can only remove rejections. This gives an exact set cover problem on the zeros of the table. Dropping dominated rejection sets cannot increase the optimum. Branch on one uncovered zero and try each lane rejecting it. The ordinary solver accepts up to seven pieces on each side and stops without certifying an answer past 250,000 search states. The identity constructor uses middle ranks directly and accepts up to 4,096 pairs.

Run `python -B -m unittest lab.test_comb_fit` from the root. The [tests](../../lab/test_comb_fit.py) enumerate all six positive tooth heights for every single-lane candidate on small grids. They compare the minimum against the compiler for 265 tables without isolated rows or columns under five settings, 1,325 cases. They check the seven-pair profile at both extremes, and recover 7, 5 and 4 lanes for the seven-point Fano incidence table with level bounds 2, 3 and unrestricted respectively.

## Prior work and limits

* [Ganter and Wille, *Formal Concept Analysis*, §6.4](https://link.springer.com/book/10.1007/978-3-642-59830-2) develop the bounded Ferrers and lattice dimension relationship. The antichain and dimension results have mathematical antecedents.
* [US4595250A, background](https://patents.google.com/patent/US4595250A/en) describes earlier opposite combs for preventing connection errors. [Hader and Patitz, Theorem 1](https://arxiv.org/pdf/1903.05774#page=7) use geometric features to encode tile compatibility. [Demaine and Demaine, §7](https://erikdemaine.org/papers/Jigsaw_GC/paper.pdf#page=11) use complementary tab and slot patterns. None of the basic ideas of combs, geometric coding or binary connector shapes is a priority claim here.
* The proposed contribution to investigate is the sharp conversion from error and manufacturing increments to allowed height, together with its use to choose a physical implementation. The proofs are mathematical. They do not validate friction, compliance, alignment, or any printed sample.

Independent errors matter. A common scale applied equally to all lengths cancels. Distinct left and right roles also matter. If each label must mate with an identical copy in the same registration, every diagonal fit forces each tooth below half the fitting limit, so every pair fits. That change alone destroys exclusive matching.

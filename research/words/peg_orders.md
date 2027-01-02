# Half as many passes for the third peg

The [three-survivor puzzle](hand_gap.md) asks for a thread held by every triple of pegs and freed by every pair. Here a **round** visits each peg once clockwise, then each once counterclockwise. Clockwise visits follow a common baseline order or its reverse, chosen independently each round. Counterclockwise visits may use any permutation. Count the actual scheduled turns before simplifying the word.

**Exact capacity.** With $l$ rounds of which $h$ have reversed clockwise order, the maximum number of pegs is

$$
2^{\binom{l}{h}}.
$$

For capacities below three interpret the triple requirement as vacuous. Maximizing over $h$, the least number of rounds for $n\ge3$ is

$$
l_*=\min\{l:\binom{l}{\lfloor l/2\rfloor}\ge\lceil\log_2 n\rceil\}.
$$

Consequently the **unrestricted** free-word minimum satisfies

$$
L(n)\le 2nl_*
=n\left(2\log_2\log_2 n+\log_2\log_2\log_2 n+O(1)\right).
$$

The asymptotic expression follows from the central binomial estimate $\binom l{\lfloor l/2\rfloor}=\Theta(2^l/\sqrt l)$. This halves the previous [four-pass construction's](hand_gap.md#a-short-recipe-for-any-number-of-pegs) leading coefficient. The unrestricted lower bound there has leading coefficient one. This proof leaves a factor of two for arbitrary words.

| Rounds | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Clockwise rounds in reverse | 1 | 1 | 2 | 2 | 3 |
| Peg capacity | 4 | 8 | 64 | 1,024 | 1,048,576 |
| Turns per peg | 4 | 6 | 8 | 10 | 12 |

## What to wind

Use peg numbers in increasing order. As in the [thread model](hand_gap.md#which-physical-model), each turn leaves and returns to a common home, with the thread laid higher as the winding proceeds. Pulling pegs deletes their letters. A projection frees when it reduces to the empty word by adjacent inverse cancellations. Reset by removing all pegs. This is an idealized model with enough slack and no crossing ambiguity.

Number bit positions from the right in the binary representations of $0,\ldots,n-1$. Give each position a distinct $h$-element subset of the $l$ rounds. For round $i$ use the following recipe.

1. Wind clockwise in decreasing order for the first $h$ rounds and increasing order thereafter.
2. Rank the pegs by the numbers obtained after flipping bits whose subsets contain $i$. Visit the original pegs counterclockwise in **decreasing** rank.

For five pegs, one-based numbers and minus signs for counterclockwise give

~~~text
 5  4  3  2  1
-5 -3 -4 -1 -2
 1  2  3  4  5
-5 -2 -1 -4 -3
 1  2  3  4  5
-4 -3 -2 -1 -5
~~~

This costs thirty turns in the stated format. A free choice of schedule can do it in [twenty-two](hand_gap.md#answers).

## Pair cancellation forces a fixed number of reversals

Write a round as $P_i J_i^{-1}$, where $P_i$ is the clockwise permutation and $J_i$ lists the negative visits backwards, with signs removed. For $a<b$ define its color $C(a,b)$ to be the set of rounds where $J_i$ puts $b$ before $a$.

On this pair the two possible orders are $U=ab$ and $V=ba$. The round projects to the identity, $UV^{-1}$ or its inverse. Their product is exactly

$$
(UV^{-1})^{|C(a,b)|-h}.
$$

Since $UV^{-1}$ is cyclically reduced and nonempty, cancellation holds precisely for $|C(a,b)|=h$. In the recipe the order comparison depends only on the most significant bit on which $a,b$ differ, using zero-based numbers. Thus the color is exactly the subset on that bit. The same calculation works for any list of permutations $J_i$.

## A signed count gives the exact triple test

For $a<b<c$ count ordered subsequences of the three distinct labels $a,b,c$, giving each subsequence the product of its three turn signs. An adjacent inverse cancellation cannot change this integer. No subsequence counted uses both neighbors, and choices using one are paired with opposite sign. An empty projection has count zero.

Fix a particular occurrence of $b$. Its contribution equals its sign times the signed number of earlier $a$ turns times the signed number of later $c$ turns. Whole rounds outside its own contribute zero to both factors.

* At clockwise $b$, either there was no earlier $a$ this round, or the two $c$ turns are both later. Its contribution vanishes.
* At counterclockwise $b$, the factors are $1$ and $-1$ respectively if it comes first among the three counterclockwise turns. Otherwise at least one factor is zero. Multiplying by the negative sign gives one precisely in the first case.

So the count is the number of $J_i$ putting $b$ last, namely

$$
|C(b,c)\setminus C(a,b)|.
$$

Once pairs clear, both colors have size $h$. If they differ, this count is positive and the triple catches. If equal, each restricted $J_i$ is either $abc$ or $cba$, since it orders both adjacent pairs alike. The same two-order power calculation as above, now with $U=abc$ and $V=cba$, proves the triple clears. Therefore **the triple catches exactly when its two consecutive pairs have different colors**.

In the bit recipe the leading differing positions for $a,b$ and $b,c$ cannot coincide. The middle number would require both values at that bit. The colors therefore differ. This proves achievability, including for the full set of $2^{\binom{l}{h}}$ binary strings. By further deletion every singleton clears. Every larger set containing a triple catches.

## Why no other negative orders can do better

There are at most $q=\binom{l}{h}$ possible colors. Give each peg $b$ the subset of colors seen on pairs $(a,b)$ with $a<b$. These subsets are all different. For $b<c$ the color of $(b,c)$ occurs at $c$ but cannot occur at $b$, by the triple test. Thus $n\le2^q$. This argument permits arbitrary choices and placement of the $h$ reversed positive passes.

Compare the ordered path argument in [Milans, Stolee and West](https://dwest.web.illinois.edu/pubs/ordram.pdf) and [the simply 3-suitable permutation construction](https://www.sciencedirect.com/science/article/pii/S0012365X11002627). Here a vanishing pair forces a fixed-size color, and the signed count detects the forbidden same-color path in the winding. The earlier [preprint of Verhoeff, §8](https://arxiv.org/pdf/2605.27617#page=17) asks about small unrestricted minima. No historical priority claim follows from these comparisons.

## Reproduction

~~~text
python -B lab/test_peg_orders.py --show 5
python -B lab/test_peg_orders.py
~~~

The [constructor and tests](../../lab/test_peg_orders.py) check both possible closer pairs in a triple, the signed count with different incoming pair counts, direct free reduction on every pair and triple for sizes 3 through 18 and 23, 32, 33, and capacity thresholds up to ten rounds without expanding large words. The bounds are mathematical proofs in the stated model. No Lean check, tactile measurement or physical test is claimed.

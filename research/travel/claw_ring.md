# A ring of K claws never needs more than K minus two reversals

Several claws sit around one turning ring. The ring carries two teeth for each claw. One tooth opens it and the other closes it, whichever way the ring turns. All claws must be open at once. **If a ring with $K\ge2$ claws can be solved at all, then $K-2$ changes of direction are enough from any start. For every $K$ some ring needs exactly that many.**

This settles how deep [Talon](../puzzles/puzzle_ideas_sliding.md#talon) can be. Its ring of five claws needs three reversals, so no other ring of five claws does better. More clicks per turn do not help. Another claw does.

## Model

The ring turns past marks on a circle. Claw $j$ has an opening mark $a_j$ and a closing mark $b_j\ne a_j$. Passing $a_j$ in either direction opens the claw and passing $b_j$ closes it. Marks of different claws may coincide. The player may stop anywhere between marks. Only changes of direction are counted. Turning far is free, and so is the choice of the first direction.

Each claw remembers the last of its two marks that was passed. A full turn passes every mark, so it wipes out the past.

## Test one stopping place

Stand at a stop $p$ and look at claw $j$. Going right from $p$ you meet one of its marks first and going left you meet the other first. Call the claw **right-handed** if the first mark on the right is the opening one. Let $\rho_j$ be the distance to its first mark on the right and $\lambda_j$ the distance to its first mark on the left.

**Theorem 1.** The ring can be solved at $p$ exactly when there is no right-handed claw $j$ and left-handed claw $k$ with $\rho_j\ge\rho_k$ and $\lambda_j\le\lambda_k$.

*Proof.* Follow the last swings around $p$. A right-handed claw ends open when some swing to the right reaches $\rho_j$ and no later swing to the left reaches $\lambda_j$. The left-handed case is the mirror image. Opening $j$ after $k$ is therefore possible only if $\rho_j<\rho_k$, and opening $j$ before $k$ only if $\lambda_k<\lambda_j$. The stated pair rules out both.

Without such a pair each comparison of a right-handed with a left-handed claw leaves at least one order. If it leaves only one, the later claw is at least as near on both sides and strictly nearer on one. These forced orders have no cycle. Number the swings alternately right and left. Going from the farthest claws inward, give each claw the first swing of its own side that comes after all claws forced before it. Let each swing just reach the farthest claw it has to open. No swing closes a claw opened earlier, because that would be a forced order the other way. $\square$

This numbering also gives the fewest reversals at $p$. Try both directions for the first swing and subtract one from the number of swings. It takes about $K^2$ comparisons for each stop.

## No ring needs more

**Theorem 2.** A solvable ring with $K\ge2$ claws can be solved from every start with at most $K-2$ reversals.

*Proof.* Consider winning paths whose first leg is at least a full turn. Any start can use them. Take one with the fewest reversals $m$. Its legs are numbered $0$ to $m$. Suppose $m\ge1$, since otherwise there is nothing to prove.

*The legs get shorter.* A later leg of a full turn could have been the first, so legs $1$ to $m$ are shorter than a turn. Make leg $0$ longer than all of them. Suppose some leg is no longer than the next one and take the first such leg $i\ge1$. Leg $i-1$ is longer than it. So the marks along leg $i$ were passed just before in the opposite direction and are passed again at once in that direction. Deleting this detour changes no claw and saves two reversals, a contradiction. Hence each leg after the first stays inside the one before it.

*Every leg has a claw of its own.* Assign each claw to the leg that passes one of its marks last.

- Suppose leg $0$ has no claw. Start with leg $1$ instead and lengthen it backward to a full turn. This saves a reversal.
- Suppose leg $i$ has no claw, where $1\le i<m$. Stop leg $i-1$ early, where leg $i+1$ ends, and leave out legs $i$ and $i+1$. Claws of earlier legs have no mark along leg $i$ and keep their state. Claws of leg $i+1$ now get the same last mark from leg $i-1$, which passes that stretch in the same direction. Later legs are unchanged. This saves two reversals.

*The last leg has two claws.* If it has none, stop before it. If it has only one claw $c$, then it passes only marks of $c$, each at most once, and the last of them is $a_c$. The longer leg $m-1$ passed $a_c$ as well. Stop that leg just after $a_c$. All that is left out is at most the mark $b_c$. So $c$ is open, the other claws are as they were at the end, and a reversal is saved.

Each case contradicts the choice of $m$. So $K\ge m+2$. $\square$

## Rings that need every one

Place the marks in the cyclic order $l_K,\dots,l_2,l_1,r_1,r_2,\dots,r_K$. Claw $j$ has the marks $l_j$ and $r_j$. It opens at $l_j$ for odd $j$ and at $r_j$ for even $j$.

**Theorem 3.** From the position with all claws closed this ring needs exactly $K-2$ reversals.

*Proof.* Stop between $l_{i+1}$ and $l_i$. Claws up to $i$ have both marks on one side. Among them the odd ones are right-handed, while among the others the even ones are. Going right every claw up to $i$ comes before every later one, and going left it is the other way round. By Theorem 1 an even claw up to $i$ and an even claw after $i$ exclude each other. So either $i\le1$ or no even number lies above $i$, which means $i\ge K-1$. Between $r_i$ and $r_{i+1}$ the same argument with odd claws leaves $i=0$ or $i\ge K-1$. In each case at least $K-1$ consecutive claws lie on the same side of the cut. They are nested and alternate in hand, so Theorem 1 forces them into different swings, one after another. Each claw starts closed and must be opened by one of these swings. That takes at least $K-1$ swings and $K-2$ reversals.

To solve it, pass the opening mark of claw $K$ toward the middle and go on just past the opening mark of claw $K-1$ on the other side. Turn back just past the opening mark of claw $K-2$, and so on down to claw 2. Then stop between $l_2$ and $l_1$. Later swings are too short to touch the claws already open. The final swing also opens claw 1. $\square$

The position with all claws closed can be reached by turning. Exchanging the two kinds of tooth gives the mirror image of the same ring, which can be solved too.

## Checks and limits

[`test_claw_ring.py`](../../lab/test_claw_ring.py) searches every state and compares it with the quick test. It covers every ring of up to three claws and up to six marks, random rings of up to six claws, the nested rings up to nine claws and the published Talon ring. All agree.

- The count ignores the distance turned. Talon's hardest start takes 33 clicks.
- Every claw has one opening and one closing tooth. Claws with more teeth are not covered.
- The proof is about ideal claws. It does not say how well a printed peg changes lanes.

## Related results

Each claw is a relay that remembers which of two thresholds was passed last. In the [Preisach model](https://en.wikipedia.org/wiki/Preisach_model_of_hysteresis) of magnetic memory many such relays follow one input on a line, and a larger swing [wipes out the smaller ones](https://doi.org/10.1103/PhysRevLett.56.1518) before it. The first step of Theorem 2 is that same fact on a circle. A brief search found no earlier bound on the number of reversals. Dial locks also open after swings in alternate directions, but there one wheel drives the next.

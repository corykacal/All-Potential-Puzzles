# A finite table that repeats without a seam error

**Every periodic sequence of permutations can be played by the same two-move formula.** This includes every list chosen for one period, with repetitions or identities anywhere. Allow every nonnegative integer $i$. Use the same exponent in all three powers and repeat once.

$$
W_i=\big(X^{6i+3}Y^{6i+3}(XY)^{-(6i+3)}\big)^2.
$$

Products are in traversal order. Given a period of $n\ge1$ permutations $h_i$ on $d\ge1$ letters, construct $X,Y$ on $72dn^2$ slots. On two copies of the letters at home $W_i$ performs $h_{i\bmod n}$. It fixes every other slot. The full output permutation is observed. Each query uses $8(6i+3)$ single moves counting inverses. To reset, undo the moves in reverse. For this finite device indexing modulo $n$ before playing is also valid.

Conversely, on a finite kit the orders of $X,Y,XY$ have a common multiple, so every such output sequence is periodic from its first term. Thus this particular word, with kit size allowed to vary, gives exactly the periodic tables. The [exact range theorem](power_range.md) puts compatible finite tables together and characterizes the groups that arise.

## Fourteen positions on a six by six grid

Take the [square tape](power_tape.md#how-to-operate-it) on the torus of side $m=6n$ with the new addresses $3,9,\ldots,6n-3$. Keep the two doubled-cycle reflections, the same placement of the lamps, and the same two moves. The new squares are disjoint even across the seams. The left squares use columns $s-1,s$ and rows $0,1$, the right ones columns $-1,0$ and rows $s-1,s$ for $s\equiv3\pmod6$.

Each of $X,Y,XY$ has order $6n$, since the first and third are changes of labels of unit translations, and the second is itself a translation. It suffices to check $0\le i<n$.

Reduce the [fourteen potential occurrences](power_tape.md#why-every-other-site-resets) modulo six. Every address $s$ and queried length $t$ reduces to three.

| Reading | Left square | Right square |
|---|---|---|
| Initial | $(3,1),(3,0),(2,1)$ | $(0,3),(0,2),(5,3)$ |
| East endpoint | $(0,1),(0,0)$ | $(3,3),(3,2)$ |
| North endpoint | $(3,4),(2,4)$ | $(0,0),(5,0)$ |

The only repeated residue pair is $(0,0)$. Within a single occurrence type, one coordinate determines $s$ modulo $6n$ and hence the list entry. Between the two exceptional types we need $(s-t,0)=(0,s'-t)$ modulo $6n$, forcing both entries to be the one requested. Thus the only collision occurs at home and all other slots return after squaring.

## What Lean proves

[TapeReadout.lean](../../proofs/TapeReadout.lean) proves existence of a single pair of permutations for every supplied table, including all support conditions. The theorem `simultaneous` covers the [shorter addresses](power_tape.md) on side $6n+5$. The theorem `cyclic` covers **every natural index** on side $6n$ when $n>0$. The entire permutation equals the prescribed action on the two home copies and identity elsewhere. The theorem `relations` verifies preservation and reflection of signed word equations.

[TapePeriod.lean](../../proofs/TapePeriod.lean) verifies the modular collision calculation. Theorem `stride_lower` proves that every positive stride below six fails its fourteen-position separation test for a full integer progression. The test uses the specified square locations. It gives no lower bound for constructions with different placements.

The Lean proofs use classical choice for reflections and lookup. The concrete Python implementation is tested independently. Run `python -B lab/check_station.py` for the formal audit.

## Checks

~~~python
from lab.power_tape import compile_tape
kit = compile_tape([(1,0,2), (0,2,1)], periodic=True)
assert kit.slots == 864
assert [kit.run(6*i+3, 0) for i in range(8)] == [2,0]*4
~~~

Run `python -B lab/test_power_period.py`. The [checks](../../lab/test_power_period.py) compare direct full-permutation products on periods one through six, including a third period without shortening the queries. The same exponent also reads one signed integer in four different finite projections. For the two independent cyclic dials of sizes two and three all six combinations occur. No fabrication or physical trial is claimed.

# Eleven tilts per bit in a three-dimensional maze

For the shortest general command at this volume, see the [six-tilt construction](tilt_depth.md). The eleven-tilt encoding here makes the two letters distinguishable by command counts. That distinction matters for [equal-weight solutions](../spaces/solution_prior.md).

**Construction.** Take any nonempty binary transition table on $n$ states, including constant maps, self-loops and states with no incoming transition. A single connected grid maze fits in a box with each side $O(\sqrt n)$. It has one marked cell per state. The following two fixed commands implement the table.

| Bit | Tilts, in order |
| --- | --- |
| 0 | $+z,+y,+x,+z,+x,+y,+z,-y,-x,-z,+x$ |
| 1 | $-z,+y,+x,+z,+x,+y,+z,-y,-x,-z,+x$ |

**Every shortest command between marked cells is a concatenation of these commands.** The same is true when one command must transform any given tuple of starting states into a specified tuple of final states. More generally any command ending on a marked cell from one marked start has a common decoding for all marked starts. There is no need to assume that the player follows the two commands.

### Try it

Take the transition table below. Start at state zero. Reach state two in at most 22 tilts, or make all three possible starts arrive at a common marked cell in as few tilts as possible.

| State | Bit 0 | Bit 1 |
| ---: | ---: | ---: |
| 0 | 1 | 0 |
| 1 | 2 | 0 |
| 2 | 0 | 2 |

Run `python -B lab/tilt_space.py 1,0 2,0 0,2 --segments` to print the three state cells, commands and inclusive axial segments defining the free cells. The [constructor and local checker](../../lab/tilt_space.py) use only the Python standard library. Omit the last flag to skip listing segments. All cells outside their union are blocked.

**Solution.** The first goal needs two zeros, hence 22 tilts. For the second, apply 1, then 0, then 1. The successive images of the three states are $\{0,2\},\{0,1\},\{0\}$. A single 1 cannot synchronize and two bits cannot either. Requiring a marked finish therefore takes 33 tilts.

## What is being simulated

A tilt chooses one of the six signed coordinate axes. Each point slides to the farthest free cell before the first obstruction on its line. A blocked point stays still. Only stopped points may turn or count as a finish. Several starting cells represent alternative starts under identical commands, or independent noninteracting points. They cannot block one another.

The planar precedent is [Fekete et al., *Tilt Automata*, section 4, Observation 9 and Lemma 10](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/2026-tiltautomata_socg.pdf#page=9). They give four moves per bit with quadratic planar area and a common normalization of commands. Here we seek $O(n^{3/2})$ volume in three dimensions, keeping the common normalization. The challenge beyond routing permutations is to merge many incoming commands into one state, while preventing a backward tilt from selecting a different predecessor.

## A square per destination

Set $k=\lceil\sqrt n\rceil$. Place the state cells in the first $n$ slots of a row-major $k$ by $k$ grid with pitch eight. Grid slot $(i,j)$ is the cell $(8(1+i),8(1+j),0)$ with indices starting at zero.

A request is a source state and a bit. Group the $2n$ requests by destination. For a group of size $a$ take a square with side $s$ the least power of two with $s^2\ge a$. The total allocated area is less than $8n$. Pack the squares without overlap in a square of side $L$, the least power of two whose square covers the total area. In particular $L<2\sqrt{8n}$.

For a deterministic packing, sort by decreasing side, breaking ties by destination. Number the large square in Morton order, interleaving the binary digits of its column and row with the column bits in even positions. Take consecutive index intervals of length $s^2$ for the sorted squares. Each begins at a multiple of $s^2$ since every previous larger size divides into whole blocks of the current size. Varying the low bits of such an interval sweeps precisely one aligned square. Let $l\le L$ be the actual larger span of the occupied slots, measured from the grid origin.

Put this second grid on the deck at $z=T=4(k+l+1)$. Its slot $(i,j)$ uses
$$
x=8(k+1+i),\qquad y=8(k+1+j).
$$
Each group occupies the first $a$ slots of its square in row-major order, sorted by source then bit. Write $(u,v,T)$ for its lower left slot. Define
$$
X=u+8s-4,\qquad Y=v+8s-4.
$$
Cut the following two kinds of runs on this deck.

* For each occupied row at coordinate $y$, a horizontal run from $(u-1,y,T)$ to $(X,y,T)$.
* For each square, a vertical run in the deck from $(X,v-1,T)$ to $(X,Y,T)$.

From any occupied slot, $+x$ then $+y$ sends the point to that square's common exit $(X,Y,T)$. Every slot lies strictly inside its row run. Every right row end lies strictly inside the second run. Hence even negative commands along these runs cannot stop at an input slot or select a different row end. The unused space between squares keeps all these systems separate.

## Routing there and back

The wiring uses a separate height for runs that would interfere. It uses the same input-column and output-row rule as the [permutation router](../../lab/tilt_router.py). We give the full assignment here.

**Outward.** For each bit independently, assign positive integer colors to its requests in source order. Give each request the least color not already used by one with the same source $x$ or the same slot $y$. There are at most $k$ sources on a column and at most $l$ slots on a row, so colors never exceed $k+l-1$. Turn color $c$ into height $h=4c$ for bit zero and $h=-4c$ for bit one. Route from state $(a,b,0)$ to slot $(u',v',T)$ along these successive endpoints:
$$
(a,b,h),\qquad(a,v',h),\qquad(u',v',h),\qquad(u',v',T).
$$
The last movement is positive for either bit. Both choices on the first line go straight through their shared state.

**Return.** Use one link per nonempty square. Its exit $(X,Y,T)$ returns to the destination state $(a,b,0)$. Assign colors greedily again, avoiding equal $X$ and equal destination $b$. There are at most $l$ exits per column and $k$ states per row. Use height $H=T+4c$. The successive endpoints are
$$
(X,Y,H),\qquad(X,b,H),\qquad(a-4,b,H),\qquad(a-4,b,0),\qquad(a,b,0).
$$
This takes five tilts and completes the eleven. The column at $a-4$ is halfway between state columns. Add the last short approach to **every** state, even if there is no returning link to it.

**Blind ends.** On every outward or return segment except the initial signed $z$ choice, extend the beginning **one cell backwards** along that segment. For instance, the last approach really starts at $(a-5,b,0)$. The two runs on the merging deck already include their backward extensions. When multiple points join a run the extension is only before its first entrance. A reverse tilt overshoots the entrance and stops in the blind end. Only the opposite command can leave that end, bringing the point to the forward end of this same run.

### Checking every possible turn

The free cells are the union of these axial runs and the connecting comb described below. The following facts prevent unintended turns.

* In an outward layer there is at most one run parallel to $y$ at each state-column $x$ and at most one parallel to $x$ at each slot-row $y$. These are the two color restrictions. A crossing between unrelated runs is strictly internal to both. The source and slot ranges are disjoint on both axes. Thus the only possible end of one run on the other's line is the intended bend, which is unique by those same restrictions.
* A state shaft parallel to $z$ can meet an outward horizontal wire only on its first leg parallel to $y$. A slot shaft can meet it only on its second leg parallel to $x$. Unless the shaft belongs to this wire, neither run ends there. All state shafts use distinct state cells and all slot shafts use distinct slots.
* The same reasoning applies within the return layers above $T$. The descending shafts have $x=a-4$, distinct from state columns and smaller than every slot column. Their $y$ lies in the state band, away from the outward runs parallel to $x$. Consequently they miss the outward wiring, including its input shafts. The short final approaches at level zero meet their state shafts only at the intended endpoints.
* On the merging deck the occupied slots and square exits are distinct. Each ascending slot shaft ends at an interior point of a row. The upward shaft from a square exit starts at the far end of the column joining its rows. No return shaft descends through the square.
* Before the one-cell extensions, all endpoints and crossings are on the grid of pitch four. Disjoint runs then have distance at least four. After extending beginnings there remains at least one blocked cell between any unrelated disjoint runs. At a crossing, the nearest different grid intersection is at least four cells away. The extension behind an intended turn has no perpendicular exit. A point in the interior of an unrelated crossing cannot turn there since it slides through without stopping.

To connect even a disconnected table geometrically, join the state shafts at $z=2$ along $y=8$ from $x=8$ to $8k$. At each state column join the rows from $y=8$ through $8k$ there. Omit the comb if $k=1$. Every column has a state in the first row. No reachable stop acquires a new neighbor. The state turns and final approaches have $z=0$ and the first positive layer has $z\ge4$. The only backward extensions that could reach $z=3$ from that layer are at slots in the separate grid. Therefore the comb is invisible to all trajectories from marked states, although the free-cell graph is connected.

## A common decoder for arbitrary tilts

Label a point by its progress through a command. This information is maintained by the observer. When starting at any marked cell all six directions have the same interpretation across all states.

* At a state, either $z$ direction starts its bit. The negative $x$ direction goes to the blind end of the final approach, from which only $+x$ can return. Other directions leave the point still.
* At the first turn, reversing the first tilt goes to the first turn for the **opposite bit at the original state**, passing through the state without stopping. Record this as a change of the tentative bit.
* At each turn the prescribed next direction advances one stage. Its opposite goes to the blind end of that next run. Leaving that end completes the stage. Except for the first turn, reversing the preceding direction goes to the blind end of the preceding run, whose exit just restores this turn.
* At a blind end only the direction back down its run changes the position. All other unspecified commands are blocked.

These rules hold after mergers too. The next run after a merge is determined by the row or square already reached. There is no choice of a predecessor by reversal. The preceding geometric check excludes any other stop by induction. In particular all copies under common control have the same stage, tentative bit and blind-end status. Complete the bit only when its last $+x$ reaches the new marked cell.

This gives a transducer of constant size independent of $n$ and the transition table. The function `decode` returns the completed bits and whether the current position is marked. Whenever the finish is marked, the decoded word acts on **every** starting state exactly like the tilt command. Completing a bit takes at least eleven tilts. Each stage requires its advancing command. Changing the tentative bit, entering a blind end or waiting requires extra tilts. Equality in the eleven-per-bit bound therefore forces the two displayed commands with no extra motions.

It follows that minimum lengths for any transformation between marked tuples multiply by eleven, with a bijection of shortest words. In particular this applies to reaching a set of accepting states, or to bringing a chosen set to a single marked cell. An arbitrary noncanonical command can still have a valid decoded effect. Rejecting every noncanonical string by position alone is impossible, since repeating any tilt immediately never changes the result of that tilt.

### Gathering away from a mark

Let $r$ be the minimum number of bits bringing a subset of at least two distinct states to one state. If no such word exists, no tilt sequence can gather it. Otherwise the shortest length to gather **anywhere** is one of
$$
11(r-1)+5,\qquad 11(r-1)+6 .
$$

To prove the upper bound, perform the first $r-1$ commands of a shortest synchronizing word and the first six tilts of the last. All requests for the same destination have then coalesced at its square exit. For the lower bound, consider the earliest gathering point. Before reaching the merging deck, distinct current states remain distinct even under tentative bit changes and visits to blind ends. They occupy separate stops for their requests. On the deck, different squares stay separate, and the return wires have distinct stops for distinct destinations. Thus gathering requires at least the first row motion, the fifth tilt of this bit, possibly in reverse to the row's blind end. All the remaining states must be making requests for the same destination. Appending this bit to the already completed bits is a synchronizing word. This proves the lower bound and the impossibility statement. A singleton already needs zero tilts.

## Size, tests and limits

The two routing stages have $O(k+l)$ layers. All three box spans are $O(k+l)=O(\sqrt n)$. There are $O(n)$ straight segments and at most $O(n^{3/2})$ free cells, including the comb. Greedy coloring takes $O(n^{3/2})$ elementary set membership tests. This is a volume bound, with no claim that eleven commands is best.

The [open-cell bound](tilt_bound.md) proves that the volume exponent is best possible in the worst case. Apply it to pairs of permutations with one marked cell per state and the common deadline of eleven tilts. The decoder precludes any third nonidentity successor at that deadline. For permutations alone [a different board](tilt_router.md) reduces the command count to eight.

Run `python -B lab/test_tilt_space.py --full`. The [tests](../../lab/test_tilt_space.py) expand the actual voxel unions for all 746 binary tables on one through three named states and larger examples including a single destination for all inputs. From every listed stop they replay all six directions to a wall and verify the promised next stop. On selected tables they also search the whole tuple of simultaneous starts, comparing all shortest marked transformations and checking the gathering bounds. The connectivity test includes tables with isolated states.

The code produces a grid model. A physical implementation would have to prevent premature turning, keep the token centered at crossings, and stop it reliably at each wall. No claim about gravity, friction, collision between tokens, fabrication or player tests is implied.

# One traveller among devices that change when it passes

Many puzzles are one ring, ball, key or marker that walks through flaps, latches and turnstiles, and each of them changes when it is passed. How many raw devices are there, if devices may be joined by corridors and a network may stand in for a device?

**Answer.**

- **One device builds all of them.** This is known. We add a door that does it without ever trapping the traveller, and the right number of copies up to a constant factor.
- **The list of raw devices is still infinite** if two devices count as the same only when each builds the other. A turnstile that stops after 2 passes cannot be built from turnstiles that stop after 3, nor the reverse. Stops add up like coins. There are even more toolkits than any numbered list can hold.
- **One property separates the two: does using one lane change another lane?** If not, no network of such devices ever makes a switch that works at a distance, and endless variety lives here. If so, and if every pass can be undone, the device already builds a whole large class.

So a finite list of raw devices exists at the top, where one linked device builds everything, and not below it.

Status words: **Lean** is accepted by Lean in [Travellers.lean](../../proofs/Travellers.lean) without extra axioms, **written** is a complete proof without a second reading, **computed** is a finite check by [travellers.py](../../lab/travellers.py), **known** is cited. [Earlier work](travellers_prior.md) says what was read and what was not.

## Words

A *device* has finitely many states and ports. A *trip* `(s, x, y, t)` enters at port `x` in state `s`, leaves at `y` and leaves the device in state `t`. A *network* joins ports at places, and some places are outside doors. It *stands in for* a device if the same sequences of outside trips are possible. This is simulation in the literature. It ignores lengths and dead ends, so we say separately when those are kept.

A *lane* joins two ports that lead only to each other. A device made of lanes is *linked* if some pass through one lane changes at once what another lane allows. It is *reversible* if going back at once reverses every trip, and *forced* if state and entrance fix the trip. The *turnstile* `(p, q)` is one lane that can be passed at most `p` net times forward and `q` net times back. The turnstile `(1, 0)` is called a toggle: once passed, only the way back is open. Every reversible forced device with one lane is a plain corridor or a turnstile, because its passes run through the reachable states in a cycle or along a path (written).

## 1. Turnstiles: the exact law

**Theorem 1, the cut rule (Lean, `cut_rule`, `door_open`).** A network of turnstiles stands in for `(P, Q)` exactly when its least cuts from entrance to exit are `P` forward and `Q` back. This holds in every state the traveller can leave behind, so hidden wandering never spoils the network.

*Proof.* Let `X` be a set of places with the entrance `a` and without the exit `b`. Each step moves the traveller and one turnstile together. So the net passes out of `X` equal the lead `v` of the trips from `a` to `b` over the trips back, and `v` is at most the cut of `X`. If the traveller at `a` cannot get to `b`, let `X` be the places it can reach. Every turnstile on the border of `X` is unmoved and stands at its stop, so `v` equals the cut. The way back is the same. ∎

The walk of the traveller is the augmenting path of a maximum flow.

**Theorem 2, what a box can build (Lean, `builds_iff`, `builds_closed`).** From unlimited copies of the types in a box `S`, `(P, Q)` can be built exactly when it is the coordinatewise minimum of two sums of types, each type used either way round. Two bundles of parallel turnstiles in a row are enough, so flat boards lose nothing here.

*Proof.* A cut is a sum of types. The least cut forward is a sum with first count `P`, the least cut back a sum with second count `Q`. Conversely put one bundle for each sum in a row. ∎

**Consequences (Lean).**

- `toggle_divides`: `(k, 0)` builds `(m, 0)` exactly when `k` divides `m`. Primes give infinitely many devices of which none builds another. Powers of two give an endless chain, each weaker than the one before.
- `square_independent`, `no_list_of_boxes`: no turnstile `(n, n²)` is built from all others of this form together. So for every numbered list of boxes some box builds a set of turnstiles that no box on the list builds.
- `least_copies`: from toggles, `(P, Q)` takes exactly `P+Q` copies, one less than its number of states.

*Physical example.* A bar that a passing ring shifts by one notch, with seven notches, is `(6, 0)`. Two bars with four notches side by side replace it, or three with three. Bars with five notches never do, however many are used.

*One-way gates (written).* Gates that may be used `k` times in all, with `k` from a set `K`, build a gate with limit `m` exactly when `m` is a sum of members of `K`. At most a cut's worth of trips crosses a cut, and an integral maximum flow splits into that many routes to walk one after another.

## 2. Linked or not

**Theorem 3, no remote control (Lean, `no_remote_control`).** Suppose using a passage changes nothing but that passage. Passages may be one-way, breakable, random or have any memory. If a traveller at `a` cannot get to `d`, nothing it does from `a` changes whether `d` can be reached from `c`.

*Proof.* A walk from `a` changes only passages with both ends in the region that was joined to `a` by open passages at the start. If a route from `c` to `d` uses a changed passage, its part after the last one was open at the start, so `a` could have reached `d`. ∎

*Example.* No arrangement of flaps, ratchets and turnstiles with one lane each lets a treadle in one corridor open a gate in another, unless there is a way through between them.

**Reversible forced devices made of lanes:**

| Zone | Holds | Raw devices |
|---|---|---|
| Independent lanes | Corridors and turnstiles side by side | Infinitely many, ordered by Theorem 2 |
| Delayed lanes | No pass changes another lane at once, but it changes what that lane does later | Not empty. The smallest with two lanes has 4 states (computed). Order unknown |
| Linked lanes | Locking 2-toggle, 2-toggle, lock with tripwire | All build every reversible device with bounded counts (known). The 2-toggle and the lock with tripwire build all reversible devices (known) |

In the smallest delayed device lane one is free until lane two is used, and then it is a turnstile `(1, 1)`. By Theorem 3 it never builds a linked device. Corridors and turnstiles do not build it, since an unlimited lane needs a route of pure corridors and such a route stays open (written).

**With two states there are exactly five classes of reversible forced devices made of lanes:** nothing, a corridor, a toggle, a toggle beside a corridor, and everything reversible (written, using known results). *Proof.* With two states a lane is closed, free, open in one state only (a lock), a toggle, or free while flipping the state (a tripwire). If no lane flips the state that another lane notices, the first four classes remain. They differ because a network of toggles has a finite cut. Otherwise the device contains one of four linked pairs, which all build one another and everything reversible (known). The first four classes do not, by Theorem 3. ∎

## 3. One door for everything, and the price

Known: the self-closing door builds every device. Unfolded, the published network has `s + 2T` simple doors for `s` states and `T` trips, and 6 passes for each trip. **It can trap the traveller**: we rebuilt 60 random devices and 41 of the networks had traps (computed).

**Theorem 4, no traps (written, 60 random devices computed).** Take a door with a one-way treadle that opens it, a one-way treadle that closes it, and a two-way lane that is free exactly while it is open. A device with `T` trips and `u` used pairs of state and entrance is replaced by `u + 2T` such doors. Every visit from outside turns back and changes nothing, or makes one trip of the device. An exit can be reached from every inside position. A trip from `s` to `t` takes `7 + e(s) + e(t)` passes, where `e` counts the entrances in use.

*Proof.* Door `L(s, x)` is open exactly in state `s`. For trip `n = (s, x, y, t)` the traveller passes the lane of `L(s, x)` and may still turn back. It commits by opening a memory door `M(n)`. It walks the closing treadles of all `L(s, ·)` in a chain shared by all trips from `s`. At the end only the lane of `M(n)` is free. It passes, closes `M(n)`, opens a second memory door `N(n)`, walks the shared chain of opening treadles of all `L(t, ·)`, passes the lane of `N(n)`, closes it and leaves at `y`. Treadles are always passable, so nothing blocks after the commitment. ∎

**Theorem 5, the right number (written).** Fix any device with `p` ports and `q` states as the only part. Some forced devices with `s` states and `k ≥ 4` ports need at least `c·s·k` copies for large `s`, where `c` depends only on `p` and `q`. Theorem 4 needs at most `3sk` for every forced device.

*Proof.* `N` copies can be joined in at most `q^N (pN+k)^(pN+k)` ways. Use half the `k` ports as entrances and half as exits. The first entrance steps the state from `i` to `i+1` modulo `s` and uses a special exit only at the last step. So every state is reachable and can be recognized from outside. Every other entrance may send each state to any exit and any next state. Different choices allow different sequences of trips, and there are at least `(sk/2)^(sk/5)` choices. So `pN + k ≥ c'sk` with `c' = min(1/10, 1/2q)`. ∎

Single devices can be far cheaper. A device with `s` states needs at least `log_q(s)` copies, and `(m, 0)` reaches this order: store the count in binary, compare the digits with `m` from the top, then add one with carries (written). So a turnstile with `m` stops costs exactly `m` toggles and one pass for each trip, or about `log m` linked doors and about `log m` passes. **Linking saves exponentially many parts and pays in steps.**

## 4. Flat boards

**Theorem 6 (written).** Devices whose lanes are not linked and do not cross inside the device never make a crossing on a flat board. *Proof.* By the proof of Theorem 3 a place can be reached exactly when passages open at the start lead there. Two routes `a` to `b` and `c` to `d` whose ends alternate around the board share a place, so `c` reaches `b`. ∎

**Theorem 7 (written, the bound is Lean, `no_endless_passage`).** The locking 2-toggle never makes a flat crossing that stays usable without end. *Proof.* One of the two routes joins places that plain corridors do not join, since otherwise the corridors of both routes would meet. Every lane of a locking 2-toggle stays within one net pass of its start. So the trips over that route never lead the trips back by more than the number of lanes at its entrance. ∎ Demaine, Hendrickson and Lynch ask in Section 2.3 of [1812.03592](https://arxiv.org/abs/1812.03592) whether this device makes a full crossing. If full means usable without end, the answer is no. A crossing with a bounded lead is not excluded.

Known: the 2-toggle and its two-state relatives make crossings, and so do two overlapping self-closing doors. In print a bridge is cheaper.

## 5. Traveller puzzles and switch puzzles

**From traveller to switches: an exact copy (written).** Add one piece whose positions are the places of the maze. Every pass moves this piece and one device together. No two moves are independent, so no square of commuting moves is ever filled.

**From switches to traveller: every solution grows by one fixed factor (written, computed for all 255 rules on three switches and 200 on four).** Let `n` two-position switches have any nonempty set of legal settings and flip one at a time. Build a hall with one loop for each switch. Loop `i` tests the other switches by a tree of locks, passes a toggle on switch `i`, and tests the others again. Seen from the hall, the settings are the legal settings that can be reached. A shortest solution with `m` flips becomes one with `(2n-1)m` passes. The positions form the move graph with each move drawn out to a path, up to side branches that can be walked back. So loops of the move graph survive, but commuting flips no longer fill a square. The number of locks follows the length of the rules, and can be as large as the number of settings.

A copy with one pass for each flip also exists: a plain maze with one place for each legal setting and no devices at all. It is fair, but its size is the number of settings. The traveller reading is fair when it is large and stretched when it is small.

## 6. What to print

| Class | Smallest device | Printable form | Where it appears |
|---|---|---|---|
| Never changes | Corridor, one-way passage | Groove, sprung flap | Ball mazes, ramps of Turing Tumble |
| Used up | One-use passage | Peg that drops, plank taken along | Plank puzzles, mazes without revisits |
| Counts | Turnstile, `p+q+1` states | Notched bar that the ring shifts by one notch | `(1, 0)` as a swinging gate. Longer bars: none found |
| Linked, bounded counts | Locking 2-toggle, 3 states, 4 ports | Bar that blocks lane two while the ring is through lane one | None found |
| Linked, reversible | 2-toggle, 2 states, 4 ports | Rocker between two lanes | The bit of Turing Tumble is a falling-ball relative |
| Linked, not reversible | Self-closing door, 2 states, 3 ports | Flap that latches behind the ring, with a button elsewhere | Video games |
| Everything, no traps | Door with two treadles, 2 states, 6 ports | Gate with two kickers | None found as one part |

The last column is **unchecked**. It rests on short searches ([route puzzles](https://robspuzzlepage.com/routefind.htm), [Turing Tumble](https://en.wikipedia.org/wiki/Turing_Tumble)) and general knowledge. No form has been printed.

## Open

1. **How many classes of linked reversible devices?** At least three differ: bounded counts, bounded counts beside a corridor, and everything. Test case: a ring passes lane one `p` times, then lane two `p` times, in a cycle. With the locking 2-toggle, does this device build the 2-toggle for `p = 2`?
2. **The delayed zone.** Order the devices whose lanes affect each other only later.
3. **No traps from the self-closing door alone.** Does it build the door with two treadles so that an exit can always be reached?
4. **Two states, two lanes, not reversible.** Find the finite list of classes by program, with closed classes as invariants.

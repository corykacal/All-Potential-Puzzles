# Three Empty Seats

Turn six tiles over. Keep all the empty places together. **Tile 7 starts and ends the same way up, but you have to lift it at least eight times.** This is a reconfiguration puzzle found by searching for the hardest order of ten reversible tiles.

## Set up the rail

Put ten tiles in a line. Each tile has three sockets on top and three underneath. A string such as 124 means one socket each for keys 1, 2 and 4. The two faces have complementary sockets. Use **six keys each** of kinds 1, 2 and 3, and **four each** of kinds 4, 5 and 6. Keys of one kind are interchangeable. The numbers in the header give fixed seat positions.

| | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| Front | 124 | 125 | 456 | 136 | 134 | 135 | 236 | 126 | 234 | 235 |
| Back | 356 | 346 | 123 | 245 | 256 | 246 | 145 | 345 | 156 | 146 |
| **Start** | 356 | 125 | 123 | 245 | 134 | 135 | 236 | 126 | 234 | 146 |
| **Goal** | 124 | 125 | 123 | 136 | 134 | 246 | 236 | 345 | 156 | 235 |

Fill all the upward sockets. Each move makes one change.

1. **Lift** one tile. Free its three keys. Leave its place empty.
2. **Return** a lifted tile to its own seat, either way up. You must have the three keys to fill it.

After every move the empty places must form a single run of **at most three**. When full, start anywhere. Once a gap opens, extend it or fill it at either end. Close it to start somewhere else. Count one move for a lift or a return, including the associated key handling. Turning a loose tile costs nothing. No tile can be turned in its seat. Win by matching the goal exactly.

For a shorter first game use the same rail and start. Aim for **356 125 123 136 134 246 145 126 234 235**. It takes 16 moves. For an easier version of the main challenge allow four empty seats. The optimum then falls from **90 to 20**.

## How the fit builds a hidden rule

Each tile carries one of the ten partitions of six labels into complementary triples. As a result **every pair lies together on a single side of exactly four tiles**, whatever faces are up. There are four choices for its third member. Let $d_i$ count upward sockets of kind i and $c_{ij}$ count upward faces containing both i and j. Six tiles split the pair, each contributing exactly one socket of these two kinds. Hence

$$
2c_{ij}=d_i+d_j-6.
$$

When full, every one of the 30 keys is in use. The stocks alone force pair counts 3 within 123, 1 within 456 and 2 across. The [classification of these counts](face_twin_census.md#why-all-seven-match-and-why-there-are-no-others) gives exactly **seven** possible assemblies. Conversely each of those seven uses one face of every tile and meets the stock counts. This converts fifteen pair conditions to a fit test with six supplies. For $2r$ labels and all complementary r-subsets the same subtraction works with 6 replaced by the number of partitions separating the pair, $\binom{2r-2}{r-1}$.

The upward triples now program a gate. While the gate is engaged a selection of at most two numbered switches works, three work exactly when a tile displays that triple, and more fail. After release any nonempty numbered set works. All seven assemblies give identical timing tables for the gate together with any two switches on shortest plays. The all-front assembly H has two independent two-dimensional cycles in its monotone solution space. All six others have contractible monotone solution spaces. The 90-move challenge connects two of those six. For a challenge that **changes topology**, rearrange the same tiles between games.

| | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| Start H | 124 | 456 | 135 | 136 | 134 | 235 | 125 | 236 | 234 | 126 |
| Goal | 124 | 123 | 246 | 136 | 134 | 235 | 125 | 236 | 156 | 345 |

Only four tiles end reversed. The shortest solution costs **84 moves** with 2,560 shortest records, or 22 moves allowing four empty seats.

## What forces ninety moves

Two empty seats cannot change a complete assembly. Consider the first time any tile returns reversed. Until then the free keys are exactly the old faces of the lifted tiles. None of its own old keys can fill the reversed tile. The one other lifted tile would have to supply its exact complement, impossible since each partition is present once.

Three empty seats suffice even with the rail constraint. These are lower bounds for the main puzzle, **including paths with unlimited detours**.

| Seat | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| Minimum lifts | 1 | 2 | 2 | 5 | 7 | 7 | 8 | 5 | 5 | 3 |
| Minimum returns opposite the starting face | 1 | 1 | 0 | 3 | 2 | 3 | 4 | 3 | 2 | 2 |

To obtain each entry, charge one for just that event and zero for every other move. A shortest path calculation with weights zero and one gives the minimum. The ten lift minima add to 45. Every lift must be paired with a return. The 90-move solution below attains this sum, so **every shortest solution lifts every tile exactly the indicated number of times**. Seat 7 is particularly awkward. It must come back showing 145 at least four times even though both pictures require 236.

| Vacancy rule for main challenge | Reachable states from start | Shortest moves | Shortest records |
|---|---:|---:|---:|
| Run of at most 2 | 20 | Impossible | 0 |
| Run of at most 3 | 441 | 90 | 25,600 |
| Run of at most 4 | 1,006 | 20 | 768 |
| At most 3 anywhere | 6,959 | 12 | 34,128 |

The last row isolates the cost of locality. Lifting and returning each of the six changed tiles just once is sufficient there. For a circular packing puzzle with the same single-gap restriction, see [Crown Relay](../puzzles/solid_mission.md#exact-crown-transfers).

## Exhaustive search over rails

Each tile is front, back or absent. Enumerate the $3^{10}$ assignments, reject excessive key use and retain at most three vacancies. Join each state to its single-tile removals in both directions. For any rail order, restrict this graph to states whose vacant seats form an interval. Breadth-first search from the complete states gives shortest lengths. Sum the numbers of shortest records over predecessors one step closer to each source. A record distinguishes the seat and chosen face, ignoring the identities of identical keys and any orientation of a loose tile.

Relabel 123 and 456 independently. The nine front triples other than 456 form a three-by-three array indexed by the A pair from 123 and the B label from 456. Permuting the three A labels acts as all permutations of the A pairs. Reflect the line so the unique tile 456 is on the left half. No reflection can fix that tile's place. Number the rows and columns in order of first appearance. Thus the number of representatives is exactly $10!/(6\cdot6\cdot2)=50{,}400$. Test all 21 unordered pairs of distinct full assemblies per order.

| Endpoint category | Largest finite distance |
|---|---:|
| H to any other | 84 |
| Two others differing on four tiles | 82 |
| Two others differing on six tiles | 90 |

Exactly **one rail and endpoint pair** achieves 90 up to these symmetries and exchanging endpoints. Three rail and endpoint pairs achieve the maximum of 84 from H. All seven completions communicate on 2,779 rail orders. On seven orders no two communicate. These are finite maxima for full endpoints, the given stocks and the three-seat rule. Partial positions are outside that optimization.

The [checker](../../lab/test_incidence_assembly.py) tests the seven orientations against the independent twin constructor, checks the two rails and solves the separate minimum-event problems. It replays the main solution using literal sockets and gaps without querying the search graph. Add `--full` for the rail census.

~~~powershell
py -3 -B lab/test_incidence_assembly.py
py -3 -B lab/test_incidence_assembly.py --full
~~~

This combines the [trade problem for triples](face_trade_prior.md) with an addition/removal reconfiguration rule. The [token addition/removal model described by Lokshtanov and Mouawad](https://arxiv.org/abs/1707.02638) imposes a minimum occupancy for independent sets. Here stock constraints govern the oriented tiles and the locations of the vacancies matter. The census concerns these particular rules. It establishes no general complexity result or historical priority.

## A physical version to test

For a tabletop trial use ten reversible strips and thirty keyed pegs. Put six fixed lanes along each strip. Give the two ends different register shapes so the strip rolls about its long axis without reversing lane order. Use six mutually incompatible peg profiles. Each face has three blind wells. Give each installed peg a flush top with a small central bore. A three-pin gauge spanning the desired lanes then seats on a strip exactly when the three corresponding keys are present. Flat material at every other lane stops a wrong gauge. Keep the strip position and insertion depth registered to prevent a shifted test.

A hidden keeper can search the ten strips in private and report only whether a gauge seats anywhere. This reads the assembled triple rule and permits the [four-question diagnosis](face_twin_census.md#four-questions-identify-the-hidden-board). A keeper who lets the player feel which strip matched has changed the observation. The test alone does not implement the moving gate, automatic search or switch retention.

For a second game hand the completed rail to a keeper and use seven counters to retain the switch positions as in [The Fifth Question](../observation/active_probe.md#play-at-a-table). The keeper privately checks the rail whenever three numbers would be on with G. To decode the secret, find the three upward triples containing just one number from 123. For each such number write the missing member of 456. This gives the matching in order of 1, 2, 3. The main start spells **564** and the goal spells **456**. No such triples means H. For the full seven-secret challenge, hide the build and choose the assembly privately before play.

The key profiles enforce compatibility in the ideal fit model. Players enforce vacancy contiguity, filling all three wells, and returning each strip to its original seat. A printed challenge strip could identify each seat by the unordered pair of faces. All ten such pairs are distinct. To reset, reverse the recorded plays with the original insertion faces, or sort by these pairs and load the start picture. Both reset methods assume loose access to extracted keys.

Before calling this playable, test identification from anonymous shuffled single-color solids, nonmatching peg rejection, gauge tilt, reverse-face interference, extraction and reset. No CAD motion study, printed fit test, physical drop test or player trial is claimed.

## Solution for the ninety-move rail

`x` lifts a tile. `+` returns it front up. `-` returns it back up. The number always identifies a seat in the first table. The signs are absolute, even if a tile started back up.

~~~text
x5 x6 x7 -7 x4 +4 x7 +5 x8 -6 x9 -7 x10 +8 +9 +10
x5 x6 x7 +7 x4 +6 x3 +5 x2 -4 x1 +1 x4 -2 x5 -3 x6 +4 x7 -5
x8 +6 x9 -9 x6 -8 x5 +5 x8 +8 x5 -7 x4 -4 x7 +5 +6 +7
x2 x3 x4 +2 x5 -3 x6 +4 x7 -5 x8 -6 x9 -7 x10 -10
x7 +9 x6 +6 x9 +7 x10 +10 x7 +9 x6 -8 x5 +5 x8 -6 x9 +7 -8 -9
~~~

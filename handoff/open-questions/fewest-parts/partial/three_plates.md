# The best constant for three bars

S is the total number of places of three bars that can be every puzzle on n named states with one fixed reading. The library had 4n + 7 places and the lower bound 1.2247n. **Now 3n + 7 places suffice, or 3n + 8 for odd n. For large n, √3·n + O(n^(2/3)) suffice, and 1.5n + O(n^(2/3)) if stations need only be connected. For machines with one post per pair of states 1.5n is also necessary.**

Terms. A *post machine* has fixed contacts and for each pair of states its own contacts, removed exactly when the move is present. *Strict* means that stations are contractible, so the machine has the homotopy type of the puzzle. *Loose* asks only that stations are connected and corridors have two doors.

| Claim | Status |
|---|---|
| Strict, 3n + 7 places for even n, 3n + 8 for odd n (`shared`) | written sketch, and computed by the checker for small n |
| Strict, √3·n + O(n^(2/3)) (`long_pair`) | computed for small parameters, general proof not written |
| Loose, 1.5n + O(n^(2/3)) (`triple`) | computed for small parameters, general proof not written |
| Post machines with connected stations: 3n ≤ 2S + 10 | **Lean-accepted**, `three_halves` in [PlateCount.lean](../proofs/PlateCount.lean) |
| Any contacts: S ≥ 1.2534n | written sketch with a computed constant, unchecked |

[three_plates.py](../lab/three_plates.py) builds all three families and [test_three_plates.py](../lab/test_three_plates.py) rebuilds stations, corridors and moves from the tables. It passed in 22 seconds.

## Constructions

1. *Shared.* Rulers have places k r k' for each pair of states (2a, 2a+1). The place r is always open and shared. The latch of seven runs uE, EE, vE, (u odd, v even), uO, OO, vO. At "u holds even" the k' are closed, so every r belongs to the even state beside it.
2. *Two long rulers.* States are (atom a, index i), i < h. Ruler v has h wards of M rails k s k'. Ruler u has h wards g ro r m x J info_1..L. The hub on v has places d c_a e_a for each atom. The latch runs Z T C0(a) C(a) J H(a) D C(b) C0(b) T for each pair of atoms, with 2ML ≥ A(A+1)/2. The elevator (u = x_i, v = e_a, latch free) joins all copies of a state.
3. *Three plates.* Three hubs, with corner lines on hub × hub that join the plates. There are 18N² tiles, A = 6N − 1 atoms, and each long ruler has about 3hN places.

## Lower bounds

* *Posts.* Each post is a closed cell of a pair table beside a cell used by a station of the empty puzzle. A connected set of m cells has at most 2m + 2 neighbours. So 3·posts ≤ 2·cells + 6n, which gives S ≥ 1.5n − 5. For N bars the same count gives √(3N/(2(N−1)))·n (written sketch).
* *Any contacts.* If the puzzle is connected, the used open cells of each pair table form one connected set. The number of connected subsets of an a × b grid is at most 2^(κab + O(a+b)). Strips of eight rows give κ ≤ 0.954798 (`raw/relay_bars/cap.cpp`). At least half of all graphs are connected.
* The true κ seems to be about 0.944, so connectedness alone can never give more than about 1.2606.

## Partial work: closing the gap (draft)

* *If blind alleys are allowed*, that is, pieces of unnamed poses that touch one station or none, the connected count might be met, with best constant √(3/(2κ)), about 1.26. Give each block of X × Y places a pattern for the set T of present moves, all with the same number of open cells and every piece touching a street. Then one pattern lies inside another only if they are equal. For each move e and each T containing e, the latch has a term that can be passed only if the pattern is exactly the one for T.
* *If every unnamed pose belongs to one fixed pair of states*, a move is present exactly when the table meets a fixed set of cells. Then 1.5 and √3 should be exact for three plates and for two long rulers with a short latch.
* A strict machine below √3: with unequal bars and plate densities 2/3, 1/3, 1/2 one expects √(23/8) ≈ 1.6956.

## Next

Write the note `research/bars/three_plates.md`, which the programs cite, with full proofs of the three constructions. Then Lean for `shared`.

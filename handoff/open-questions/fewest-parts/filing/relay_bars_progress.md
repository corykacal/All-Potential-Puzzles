# relay_bars: progress (best constant for three bars)

S = total places of the three bars, n = number of states. "Post machine": fixed contacts plus, for each pair of states, its own contact(s) that is removed
exactly when the move is present. "Loose": stations connected, corridors with two doors. "Strict": also stations contractible (homotopy type of the puzzle).

1. SIMPLE (strict, written, not yet coded): 3n+7 for even n, 3n+8 for odd n. Rulers have k r k' for each PAIR of states (2a, 2a+1); r is always open and shared.
   Latch of seven as in wb.tight: uE, EE, vE, (u odd, v even), uO, OO, vO. At "u holds even" the k' are closed, so every r belongs to the even state beside it.
2. TWO LONG RULERS (strict, computed with plates.py, all stations collapse to a point): S = sqrt(3) n + O(n^(2/3)). States (atom a, index i), i<h.
   Ruler v: h wards of M rails k s k'; ruler u: h wards g ro r m x J info_1..L. hub on v: d c_a e_a per atom. Latch sequence per pair of atoms:
   Z T C0(a) C(a) J H(a) D C(b) C0(b) T. 2ML >= A(A+1)/2. The elevator (u = x_i, v = e_a, latch free) joins all copies of a state.
3. THREE PLATES (loose, computed with three.py, worked at first run for 7 parameter sets, all graphs n<=4): S = 1.5 n + O(n^(2/3)). Three hubs, corner lines
   on hub x hub join the plates. 18 N^2 tiles, A = 6N-1 atoms, each long ruler about 3hN places.
4. LOWER BOUND for post machines, even loose (written): each post c_e is a closed cell of a pair table beside a cell used by the empty puzzle's stations. A connected
   set of m cells has at most 2m+2 neighbours. So 3*posts <= 2*cells + 2*(number of connected pieces <= n per plate): 3n(n-1)/2 <= 2(ab+ac+bc)+6n, S >= 1.5 n - 4.5.
   So 3/2 is the exact constant for (loose) post machines. N bars: sqrt(3N/(2(N-1))) n.
5. LOWER BOUND in general (any contacts): the used open cells of each pair table form ONE connected set if the puzzle is connected. Number of connected subsets of
   an a x b grid <= 2^(kappa ab + O(a+b)), strips of h rows by transfer matrix (cap.cpp): kappa <= 0.954798 (h=8), S >= 1.2534 n. At least half of all graphs are connected.
Open: strict machines between 1.5 and sqrt 3; general contacts between 1.2534 and 1.5.
UPDATE: lab/three_plates.py + test_three_plates.py hold all three constructions (shared, long_pair, triple). proofs/PlateCount.lean is accepted by Lean (only the three
standard axioms): item 4, `three_halves`: 3n <= 2(a+b+c)+10 for post machines with connected stations. Next: the note, Lean for `shared`, then strict machines below sqrt 3
(idea: P density 2/3, R 1/3, Q 1/2 with unequal bars, expected constant sqrt(23/8)=1.6956; strict identity: for two neighbouring posts of one plate without a pure
domino beside them no third-bar place may be open to all three places concerned).

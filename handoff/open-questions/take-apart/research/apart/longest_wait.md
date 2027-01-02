# The longest wait for the first part

**How many moves can a take-apart puzzle ask for before anything comes off?** A puzzle made of N unit cubes never needs more than exponentially many in N, and a tower of identical small pieces seems to need exponentially many. If the pattern of the tower holds for every height, the largest level is 2 to a power of order N, with no logarithm.

Status: draft without a second reading. Theorems 1 to 4 are written. The tower is an example found by a program. Its level 2^p - 3 was computed for p up to 7 and is not proved for all p, so the lower half of the sentence above is a conjecture for now.

## Words

A part is a connected solid of unit cubes. A *move* slides a group of parts any distance in one of six directions. The *level* is the least number of moves until the first part or group is off. N counts all cubes, those of the box too. n is the number of loose parts.

## 1. Never more than exponential in N

**Theorem 1 (written).** If a puzzle with N cubes and n loose parts can be taken apart, its level is at most (2n+1)Q(N) + n + 1, where Q(N) <= 2^(N-1) C(5N+1,N-1) < 24.5^N.

**Proof.** *Pushing together.* Take an arrangement with all parts present. Parts that touch through faces form clusters. Take a cluster without the box and push it in one direction. Before it could run into anything it touches it, so push until it touches another cluster. If it never does, it is off. Every push removes one cluster, so after at most n pushes either something is off or all N cubes form one connected solid.

*Counting.* Call two connected arrangements alike if they are equal after exchanging parts of the same shape. A class is a connected solid of N cubes at a fixed cube of the box, cut into connected parts. Walk through it: first the whole part of the starting cube, cube by cube, then the parts that touch it, and so on. For each cube and each of its five other faces (six for the first cube) write "nothing new", "new cube of the same part" or "first cube of a new part". This list has 5N+1 entries, N-1 of them are not "nothing new", and it determines the class. So there are at most 2^(N-1) C(5N+1,N-1) classes.

*Shortest plays.* Let A_0, A_1, ..., A_L be a shortest play, with something coming off in the last move. If pushing takes something off A_t, then L - t <= n. Otherwise let c(A_t) be the class reached by pushing. If c(A_s) = c(A_t) with s < t, push A_s together, exchange the names of equal parts, and undo the pushes of A_t. This gives A_t up to names of equal parts in at most 2n moves, and the rest of the play works with the new names. So t - s <= 2n. Every class therefore occurs for at most 2n+1 values of t. QED

Without exchanging names the count would be of order N! and give only N log N in the exponent. The level does not ask which of two equal parts comes off, and this removes the logarithm.

## 2. Two parts

**Theorem 2 (written).** For one loose part A in a box B the level is at most 3*6|A||B| + 2, so at most 4.5 N^2 + 2. For every L some such puzzle has level exactly L.

**Proof.** After one push A touches B. There are at most 6|A||B| relative places where a cube of A touches a cube of B through a face. Each occurs for at most three moments of a shortest play, as in Theorem 1. For the second claim let A be a plate with one pin in a maze whose only corridor has L straight pieces at right angles, the last one open. QED

So for a fixed number of parts there is no bound on the level, but the bound in terms of N is a polynomial.

## 3. Contacts without a round trip

Two parts *meet* if in some arrangement that can be reached with all parts present a single step would push one into the other.

**Theorem 3 (written).** If the pairs that meet form a connected graph without cycles, the level is exactly the least level of its two-part puzzles: for each pair that meets, take the two parts alone, from the same home. So it is at most 18 s^2 + 2 if no part has more than s cubes.

**Proof.** When a group S comes off, some pair (p,q) that meets has p in S and q outside. The play restricted to p and q takes them apart, so the level is at least the least two-part level. For the other direction take the pair (p,q) with the least level. Without this pair the graph falls into the side of p and the side of q. Move the whole side of p the way p moves against q. From an arrangement that is reachable, the next step could only make two parts of different sides overlap if they meet, and the only such pair is (p,q), which stays apart. So the whole play is legal. QED

A box with parts that touch only the box, or a row in which only neighbors ever touch, is of this kind. Long waits from small parts need closed rounds of contacts.

## 4. Two places for each part

**Theorem 4 (written, its core is `two_places` in proofs/LongPlays.lean).** If each of n loose parts has two places before it is off and all rules concern single parts and pairs, the first part is off after at most n+1 single moves, and n+1 is reached.

**Proof.** The pose from which the first part leaves differs from home in at most n parts. By `two_places` it is reached in as many moves. One more move takes the part off. For equality let part i+1 need part i at its second place, and let part 1 leave only when part n is at its second place. QED

## 5. The tower of identical pieces

Stack p copies of one piece of 28 cubes, each turned by a quarter against the one below and two cubes higher. There is no frame. The level is 2^p - 3 in every case that was computed: a search through all arrangements, with groups of pieces sliding together over any distance, gives 1, 5, 13, 29, 61, 125 for p = 2 to 7 (`lab/apart/levels.py`). If this goes on for all p, N = 28p cubes reach a level of 2^(N/28) - 3.

Each piece slides on the one below along a straight line with five places 0 to 4. A piece at 0 or 4 needs the piece below it at 0 and a piece at 2 needs it at 4. This is the chain of proofs/ContactChain.lean, and the rule is a hairpin in which a cube of the piece two below runs.

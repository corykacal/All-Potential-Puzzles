# Which features of a puzzle no transformation removes

## The answer

Most of what players notice can be removed by a fair transformation: loops, the number of solutions, symmetry, the number of pieces, even a nested rule such as "A before B before C". These stay: the length of the shortest solution, dead ends, whether all solutions have the same parity, and the list of prime parts.

**Prime parts.** Put puzzles side by side, move one at a time, and call the pile solved when all parts are solved at once. If no position is a dead end, and every position leads to one without an idle move, then the puzzle is such a pile of prime puzzles in exactly one way. The reason is that every move spends one permission of one kind. A prime puzzle holds one permission, a pile of k prime puzzles holds k. So "prime puzzle" is an honest meaning of "raw algorithm", and there are infinitely many.

**The most surprising case.** The Chinese rings, the standard example of nested dependence, are a pile of independent switches. With n rings there are 2^n - 1 of them. The Tower of Hanoi is prime for every number of discs, so no fair transformation splits it at all. Both need about 2^n moves. Nesting in the rule does not show that the work is deep.

## Words

A puzzle has positions, moves, a start and solved positions. Only positions that can be reached count, and they are finitely many. *Two-way* means every move can be undone at once by one move.

- **Fairly equal:** a matching of positions, start with start, in which solved positions meet solved ones only and each move on either side is answered by exactly one move (strong bisimulation). The *fair form* of a puzzle has one position for each class of fairly equal positions. It is the smallest puzzle fairly equal to it.
- **Open pile** X + Y: move one part at a time, solved when both are solved at once. A solved part may be moved again.
- **Done:** solved and without moves. A pile may gain or lose Done parts.
- **Prime:** not Done, and not fairly equal to an open pile of two puzzles of which neither is Done.
- **Idle move:** a move to a fairly equal position.
- **Stretched:** moves may be answered by any number of unseen moves between equal positions (branching bisimulation where only "solved" is seen).
- **Loop keeping:** defined in Theorem 5. **Solvability only:** both can be solved or neither.

The start is taken as unsolved in the table.

## The table

"Kept" is proved below or immediate from the definition. Otherwise the smallest counterexample we know is named. These small examples were found by hand. That none is smaller was not checked by program.

| Feature | Exact copy | Fair | Stretched | Loop keeping | Solvability only |
|---|---|---|---|---|---|
| Every move can be undone | kept | removed (a) | removed (a) | kept | removed |
| A dead end exists | kept | kept | kept | kept | removed (b) |
| Length of the shortest solution | kept | kept (Theorem 1, step 1) | removed (c) | removed (c) | removed |
| Number of shortest solutions | kept | removed (d) | removed | removed (e) | removed |
| Number of loops (rank) | kept | removed (f), least number kept | removed | kept for two-way puzzles | removed |
| Move graph has two colours | kept | kept with one solved position, else removed (g) | removed (c) | removed (c) | removed |
| Every solution has the same parity | kept | kept | removed (c) | removed (c) | removed |
| Splits into parts that do not touch | kept | removed (f), prime parts kept | removed (f) | removed (h) | removed |
| Length of the longest prime part | kept | kept | removed (l) | removed (l) | removed |
| Look-alike positions | kept | removed (f) | removed | removed | removed |
| Number of pieces that move | removed (i) | removed | removed | removed | removed |
| Hands needed at once | removed (j) | removed | removed | removed | removed |
| What the player sees | not in the position graph (k) | same | same | same | same |

N is unsolved, G is solved, and the start comes first.

- (a) N1 -> G1, G1 <-> N2 (three positions) against N <-> G. What remains at the fair level is whether the fair form is two-way. If a puzzle is two-way, so is its fair form: a move from class p to class q is undone from q by reversing that move.
- (b) N -> G and N -> dead, against N -> G.
- (c) N -> N' -> G against N -> G. For the two-way version put N' in the middle of N <-> G. For colours, put one position in the middle of an edge of a triangle.
- (d) N -> G1 and N -> G2, against N -> G.
- (e) A ring of three with one solved position has one shortest solution. A ring of four with the solved position opposite the start has two. Both have one loop.
- (f) Two switches, both to be turned on, form a ring of four with two shortest solutions. A corridor of three places forms no loop and has one. They are fairly equal: match by the number of switches still off.
- (g) A triangle with one solved position against the corridor G N N G. The triangle needs three colours and the corridor two.
- (h) Two switches form a ring of four positions. A piece on a ring of three places has one loop too, and it is no product, since three is a prime number.
- (i) Two switches against one piece on a square track with four places. The move graphs are equal.
- (j) Two parts that must be lifted together against one switch.
- (k) Two boxes with equal moves can show different things. To keep the view, demand that the matching respects it. Then it is kept at every level that asks this.
- (l) A piece on a ring of five places that starts two steps from its goal is prime, so its longest part has length two. On a ring of four the same start gives two switches of length one. Both have one loop (run through the program).

With "solvability only", every solvable puzzle equals N -> G, so only solvability stays.

**Fair parity, proof.** In a two-way puzzle with one solved position g, an odd loop exists exactly when some walk from g to g has odd length. Suppose both puzzles have one solved position. Fair equality matches every walk from g that ends solved with a walk of the same length that ends solved. So both have an odd loop or neither has. *Physical reading:* a puzzle of two-place pieces moved one at a time has two colours. So a two-way puzzle with one solved position and an odd loop is never fairly equal to such a puzzle with one solved position. Status: written.

## Theorem 1. Prime parts are unique (written; steps 1, 2, 3 and 5 in Lean)

**Statement.** Let P be a finite puzzle such that from every position (i) a solved position can be reached and (ii) a position without an idle move can be reached. Then P is fairly equal to an open pile of prime puzzles, and the parts are unique up to order and fair equality. Moves may be one-way.

*Example:* wolf, goat and cabbage has ten positions and is a pile of seven switches.

**Setting for uniqueness.** Let A and B be two fairly equal piles of primes. Each part meets (i) and (ii), because a move of the pile is a move of one part. Take all positions of all parts as one finite set of *atoms*. A pile is a list of atoms. Write A ~ B for fairly equal piles. Adding the same parts to both sides keeps ~.

**Step 1. Kept readings.** A reading gives each atom a whole number and is added over a pile. It is *kept* if A ~ B always gives equal totals. Let T be a set of atoms such that piles made of T are matched only with piles made of T, and let T be reachable from every atom. Then the distance d in moves to T is kept. Proof: from a pile with total n > 0 some move gives total n - 1. Its answer leads to a pile with total at most n - 1 by induction, and one move lowers d by at most one. At n = 0 use the property of T. In Lean: `kept_distance`. So the distance to a solved position is kept (`goal_distance`). The Lean statements speak about piles of positions of one puzzle. Two puzzles are covered by writing them side by side as one list of positions.

**Step 2. Kinds of moves.** Two moves are of one *kind* if they change every kept reading by the same amount. If A ~ B and A moves to A', the answer B' has A' ~ B', so both moves have the same kind. Let a kind e change some reading. Readings are bounded, so moves of kind e cannot be repeated for ever. Let l_e(x) be the longest run of moves of kind e from x. It adds over piles and is kept by the same induction. A move of kind e is possible at a pile A exactly when l_e(A) > 0, and it lowers l_e by one. In Lean: `kept_run`, `Permit.drop`.

**Step 3. Moves that no reading sees are idle.** Call a move *null* if it changes no kept reading. Suppose from atom a every reachable atom has a null move. Match two atoms reachable from a when all readings agree. This is a fair matching: a move that is not null is answered through l_e, a null move by a null move, and solved means distance zero. So null moves among these atoms are idle, which contradicts (ii). Hence from every atom one can reach an atom without a null move (`calm_reached`). The distance c to such atoms is then kept by Step 1 (`calm_distance`).

**Step 4. Equal readings mean fairly equal.** Match two piles when all readings agree. Moves that are not null are answered through l_e, null moves because c > 0 on both sides, and solved because the distance is zero. So A ~ B exactly when all readings agree. In particular parts cancel: X + Z ~ Y + Z gives X ~ Y.

**Step 5. One permission per move.** Let p = l_e and q = l_f, and suppose a move of kind e lowers q by c > 0. Then q = p.
Apply e p(x) times from any atom x. Since q stays at least zero, q(x) >= c p(x). Let a be the amount by which a move of kind f lowers p (it may be zero or negative). Apply f q(x) times from x. Now q = 0, so p = 0 by the inequality. So p(x) = a q(x) for every x. Some x has p(x) > 0, hence a >= 1 and p(x) = a q(x) >= a c p(x), so a = c = 1 and p = q. In Lean: `one_permission`.

**Step 6. Tokens.** Call the different functions l_e *places*. Put f(x) tokens on place f for position x. By Step 5 a move of kind e takes one token from its own place and puts zero or more tokens on places. It is possible exactly when that place holds a token. Kinds with one place may differ in the tokens they make. So define the *token game*: a position is a number of tokens on each place, and the moves are these. Each token moves on its own, so the game from m1 + m2 tokens is the open pile of the games from m1 and m2.
Solved and idle are also decided token by token:
- x is solved exactly when no possible move lowers the distance to solved. So call a place solved when none of its kinds lowers that distance, and a token position solved when all its tokens lie on solved places.
- x has an idle move exactly when some possible move lowers c. So give a token an idle move when one of the kinds of its place lowers c.

Then x is fairly equal to the token game started from the tokens of x. By Step 4, null moves do not change the tokens.

**Step 7. Primes have one token.** Let x be a prime atom. It is not Done, so it has a move. That move is not null, or it is null and then c(x) > 0 and a move lowers c. So x holds some token. If it held two or more, it would be the pile of one token and the rest. The started games are finite, because the rest can stand still and every pair seen is a position reached from x. Neither is Done, since every token can move. This contradicts prime. So x holds exactly one token.

**Step 8. Uniqueness.** A ~ B gives equal readings, hence equal numbers of tokens on each place. Each prime part has one token, and two primes with the same place are both equal to the game of that one token. So the parts of A and B correspond.

**Existence.** Let T(X) be the number of fair classes reachable in X. If Y meets (i) and (ii) and is not Done, then T(Y) >= 2: with one class, either some position has a move and all are idle for ever, or none moves and Y is Done. So some kept reading g takes another value on a position y' than at the start y0. If it is larger, take x' in X with the largest g. Then x' + y' has a larger g than every x + y0, so it is a new class and T(X + Y) > T(X), since by cancellation the x + y0 give T(X) classes. If it is smaller, take the smallest g. So splitting stops by induction on T. QED

**The smallest fair form of a pile is not the product of the smallest forms.** For two-way puzzles every position of a prime has one token, so a position of the pile is known up to fair equality by the list of its parts without their order. If the pile has a_i copies of a prime with n_i positions in its fair form, its fair form has the product of the numbers C(n_i + a_i - 1, a_i) of positions. It is the plain product exactly when all primes differ. Equal parts become indistinguishable. So a graph that is prime for plain graph products, such as a corridor, can be fairly equal to a pile. Status: written. Computed: all pairs in the two-way ranges below have this size.

### Both conditions are needed (written, checked by program)

- **Idle for ever.** Let L be a switch that is solved in both places. Then L + L ~ L. So P + L ~ P + L + L for every P.
- **Dead ends.** Let F be a solved light with a button that breaks it for good, and S a switch. Then S + F + F ~ S + F. Once a part is broken, the pile is unsolvable and the switch hides everything. Without S the two fuses differ: F + F can break twice and F once.
- **Two named buttons** (written by hand, not run). Let every move carry button a or b and let answers use the same button. K1 has positions u, w with a: u -> w, b: u -> u, a: w -> u. K2 is the same with a and b exchanged. Each alone reaches positions without idle moves for each button. In K1 + K2 both buttons work in every position, so K1 + K2 ~ K1 + K1 + K2. So with names, (ii) must be asked of the whole pile.

### Computed checks

| Puzzles | Range | Result |
|---|---|---|
| Two-way, no idle moves, any solved set | fair forms with at most 5 positions, all pairs, 53,238 different piles | no second splitting |
| Same, start ignored | at most 6 positions, sizes together at most 10, 10,656 pairs | none, all sizes as stated |
| Two-way, one class of solved positions, start ignored | at most 7 positions, sizes together at most 12, 15,907 pairs | none, all sizes as stated |
| One-way allowed, (i) and (ii) | at most 3 positions, 70,116 different piles | none |
| One-way with dead ends, no idle moves | at most 3 positions, 3,544 different piles | 54 piles with two splittings |
| Two-way, idle moves allowed | at most 3 positions, 1,860 different piles | 39 piles involve L, no other failure |
| Token method | 1,039 types, and 20,000 random pairs | the parts always give the puzzle back and add up |

### The share of primes

Fair forms of two-way puzzles without idle moves, counted with their start: 2 of 2 are prime with two positions, 3 of 6 with three, 24 of 28 with four, 285 of 290 with five. Ignoring the start, 3 of 831 are composite with six positions. With one class of solved positions 1 of 899 is composite with seven. Almost everything is prime. Status: computed.

For exact copies, unique factoring of connected graphs gives the composite ones directly: 1 of 6 connected graphs with four positions, 2 of 112 with six, 6 of 11,117 with eight, 3 of 261,080 with nine, none with a prime number. The numbers of connected graphs are from memory. Status: written, totals unchecked.

## Theorem 2. The Chinese rings are a pile of switches (written, computed for n up to 7)

**Statement.** The Chinese rings with n rings, solved when all are off, from any start, are fairly equal to an open pile of 2^n - 1 switches. If the shortest solution has k moves, then k switches start off and the others start on.

**Proof.** (1) *A corridor is a pile of switches.* The corridor has places 0 to m, and place 0 is solved. Match place i with every setting of m switches in which i are still to be turned on. One move changes i by one on both sides, upward is possible exactly when i < m, downward when i > 0. Solved is i = 0 on both sides.
(2) *The rings are a corridor.* Ring 1 moves freely. Ring k+1 moves exactly when ring k is on and rings 1 to k-1 are off. Define the rank of a setting of no rings as 0. With ring n added, the rank is r if ring n is off and 2^n - 1 - r if it is on, where r is the rank of the rings before it. By induction rank is a bijection from settings to 0, ..., 2^n - 1, and all off has rank 0. The setting "ring k on, all before off" has rank 2^k - 1, the largest for k rings. A move of ring n takes rank 2^(n-1) - 1 to 2^n - 1 - (2^(n-1) - 1) = 2^(n-1) or back, a change by one. A move of an earlier ring changes r by one, so the rank by one. Conversely every rank below the top has a neighbour above. If ring n is off and r is not the largest, raise r by induction. If r is the largest, move ring n. If ring n is on, lower r, which is possible unless r = 0, and that is the top. The same argument gives a neighbour below. So the settings form the corridor with m = 2^n - 1. QED

*In the hand:* five rings take 21 moves and equal 31 light switches of which 21 are off. That the states form a path is known (`gray_code_puzzles` in index/known.md).

## Theorem 3. The Tower of Hanoi is prime (written, computed for n up to 5)

**Statement.** For every n, the Tower of Hanoi with n discs and one goal peg is prime. So its longest prime part has length 2^n - 1 from the usual start.

**Proof.** The mirror that exchanges the two other pegs A and B is a symmetry. The puzzle meets (i) and (ii), since in the solved position z no move is idle. Let y be disc 1 on A and the rest on C. Both moves from z lead to y or its mirror, so there is one kind e of move at z. Every token can move, so all tokens of z lie on the place of e. Say there are r, and suppose r >= 2. After one move e, one token has moved on and at least one is left, so e is possible at y. Moving disc 1 from A to B is an idle move at y. At z there is none, so the token that moved has the idle move. After a second e that token is still there, so the new position w has an idle move too, and its distance is 2. For n = 1 there is no position at distance 2. For n >= 2 the neighbours of y are z, a mirror of y, and disc 1 on A with disc 2 on B. So w is the last one. Its only other moves put disc 1 on C or on B, and both give distance 3. No neighbour of w has distance 2, so w has no idle move. This is a contradiction, and r = 1. In a two-way puzzle every move takes one token and its reverse takes one, so each move moves exactly one token and the number of tokens is constant. By Theorem 1 the number of tokens is at least the number of parts, in any family of atoms. So there is one part. QED

## Depth

Let the *depth* of a puzzle as in Theorem 1 be the length of the longest shortest solution among its prime parts.

**Theorem 4 (written).** Depth is kept by fair transformations. If a puzzle is fairly equal to an open pile in which every part can be solved in at most k moves, its depth is at most k. *Proof.* Split each part into primes. Their lengths add up to at most k. By uniqueness these are the prime parts of the puzzle. QED

So depth separates a pile of easy steps from real sequential work, and no fair transformation flattens it. Any depth defined by "A must move before B" in the rule is not kept: the rings have it and have depth one. What the rings do save is parts: n rings do the work of 2^n - 1 switches.

| Puzzle (computed) | Positions | Fair form | Length | Prime parts | Depth |
|---|---|---|---|---|---|
| Chinese rings, 7 rings | 128 | 128 | 85 | 127 switches | 1 |
| Hanoi, 5 discs | 243 | 64 | 31 | 1 | 31 |
| Hanoi, neighbouring pegs only, 4 discs | 81 | 81 | 80 | 80 switches | 1 |
| Hanoi, one-way round, 4 discs | 81 | 81 | 59 | 1 | 59 |
| Hanoi, four pegs, 2 discs | 16 | 4 | 3 | 3 switches | 1 |
| Hanoi, four pegs, 3 discs | 64 | 15 | 5 | 1 | 5 |
| Sliding squares 2 by 2 | 12 | 7 | 6 | 6 switches | 1 |
| Sliding squares 2 by 3 | 360 | 360 | 21 | 1 | 21 |
| Wolf, goat and cabbage | 10 | 8 | 7 | 7 switches | 1 |

**If solved parts lock.** Suppose the game stops when solved and every unsolved position can reach every other. Suppose also that it can be solved. Then the puzzle is not fairly equal to any pile X + Y with both starts unsolved. *Proof.* Let (x0, y0) be the start. Solve Y first. The solved position of Y has no moves, since together with a solved X it must have none. From (x0, solved) only positions of X change, so the distance to the goal is at most the largest distance M in X. But (x0, solved) is unsolved, so by assumption it can reach a position fairly equal to (x*, y0) with x* at distance M, and that one has distance above M. Contradiction. QED So under this reading all the two-way classics are prime, the rings included. Status: written. Uniqueness under locking is known even with dead ends (below).

## Theorem 5. A complete list of features at the loop keeping level (written)

Call two opposite moves p -> q and q -> p each other's undoing. The *histories* of a puzzle are its plays, where a move followed at once by its undoing may be dropped. They form a category. Two puzzles are loop keeping equal when these categories are equivalent, with start to start, and with the pieces of the solved set matched so that the loops inside each piece correspond.

An *island* is a set of positions joined by two-way moves. A *solved piece* is a connected set of solved positions joined by two-way moves inside its island.

**Statement.** Two finite puzzles are loop keeping equal exactly when these data agree after renaming islands: for each island its number of independent loops, the list of loop numbers of its solved pieces, for each ordered pair of islands (also an island with itself) the number of one-way moves, and the island of the start.

**Proof.** *Same histories give same data.* Counting one-way moves is well defined on histories, so the histories that can be undone are those inside islands. So islands are the classes of positions that are equal in the category, and the loops of an island form a free group whose rank is its loop number. Histories with exactly one one-way move are those that cannot be undone and are not a composition of two such. Between two islands they fall into orbits under the loops at both ends, one for each one-way move. Equivalences preserve all this. *Same data give same histories.* In each island choose a spanning tree that contains a spanning tree of each solved piece. The remaining two-way moves are a free basis of the loops, and those in a solved piece are a basis of its loops. Match bases to bases and one-way moves to one-way moves. The category is free on these, so this gives an equivalence. QED

For a two-way puzzle with one solved position only one number is left, the number of loops. So there is exactly one raw type for each number 0, 1, 2, ... *Examples:* a corridor has type 0, a piece on a ring type 1.

If commuting moves fill their squares, the number is replaced by a fundamental group and there is no such short list. This is not treated here.

## Loops that cannot be removed (written)

Let H be the fair form of a two-way puzzle.

1. If H has no idle move, every finite two-way puzzle fairly equal to it has at least as many loops as H. So the loop number of H is the least possible.
2. Some fairly equal two-way puzzle has no loop exactly when H, without its idle moves, is a tree and at most one position of H has an idle move.

**Proof of 1.** Let F be such a puzzle and F -> H the class map. Each position of F has neighbours in exactly the classes that H allows. If H has no loop there is nothing to show. Otherwise remove leaves from H until none is left, which gives the core. From a position v of F over a core class h, and a core neighbour h1 of h, walk on for ever through core classes without turning back. This is possible since each core class has two core neighbours, and the walk in F does not turn back since classes two steps apart differ. Two such walks from v with different first classes form an endless walk both ways. Its positions are never removed when leaves of F are removed. So over each core class h there is a position in the core of F with at least as many core neighbours as h. The loop number minus one is half the sum of (core neighbours - 2) over the core, and every term is at least zero. So the loop number of F is at least that of H.

**Proof of 2.** If H is a tree with an idle move at x, join two copies of H by one move between the two x. Without idle moves take H. Conversely, a loop in H gives an endless walk without turning back as above. So do two idle positions x and y: step between two positions of class x, walk to y, step between two of class y, walk back, and so on. A finite tree has no such walk. QED

*Example:* a piece on a triangle with one solved corner has a loop, and the corridor G N N G does the same without one.

## What is known

Searched: "unique decomposition of processes", "unique parallel decomposition", finite-state and perpetual processes, Petri nets up to bisimulation, Cartesian products of graphs and directed graphs, locally surjective homomorphisms, and this library. No earlier result found for Theorem 1 with puzzles that can go on after they are solved, nor for Theorems 2 to 4. The pages were read through an automatic reader that answers questions about the text, not line by line. Where a scan was garbled this is said.

- Milner and Moller, Unique decomposition of processes, 1993, https://core.ac.uk/download/28977466.pdf. Theorem 2.4: every finite (terminating) process is a parallel composition of primes in one way, up to strong bisimilarity. a* = a* + a* has no prime splitting, which is L above. Section 3 leaves the case of "live" finite-state processes as a conjecture. See Partial work.
- Luttik and van Oostrom, Decomposition orders, 2004, https://ir.cwi.nl/pub/4014/04014D.pdf. Theorem 3.13 is an abstract criterion. Corollary 4.22 gives unique splitting for processes that can terminate successfully, with deadlock allowed. This covers piles in which a solved part has no moves. Example 4.4 shows a failure with deadlock. The last pages were not read.
- Luttik, Unique parallel decomposition in branching and weak bisimulation semantics, https://arxiv.org/pdf/1205.2117. Corollary 37: unique splitting of bounded behaviour for the stretched levels when moves have names. Example 5: failure otherwise.
- Dreier, Ene, Lafourcade, Lakhnech, 2012, https://core.ac.uk/download/49267107.pdf. Theorems 1 to 4, for processes that can end.
- Sabidussi 1960 and Vizing 1963: a finite connected graph is a Cartesian product of prime graphs in one way. Feigenbaum: the directed version. Cited through https://ar5iv.arxiv.org/html/1702.05946, which extends it to graphs with loops if some position has none, and shows failure otherwise. That disconnected graphs fail is from memory, unchecked. It does not matter here, since only reachable positions count.
- Fiala and Paulusma, https://kam.mff.cuni.cz/kamserie/clanky/2007/s841.pdf, study the same class maps (locally surjective homomorphisms). No bound on loops was found there.

## Partial work

- **Lean for Theorem 1.** `proofs/KeptFeatures.lean` passes and contains steps 1, 2, 3 and 5. Missing: steps 4, 6, 7, 8 and existence. Next: define the token game on functions `(P.S -> Nat) -> Nat`, show that a position matches its tokens, that m1 + m2 is `Both` of the two games, and that the two games have finitely many positions because their positions are those of x minus the fixed rest. `Done`, `Both`, `Small` and `Prime` are already defined there.
- **Lean for the rings and for locking parts.** Not started. Next: the corridor against a list of switches (count the switches that are off), then the rank by recursion on the last ring. The locking proof needs only distances.
- **The 1993 conjecture.** If "live" in Milner and Moller means that no reachable process has a self-loop of some action at every later process, then condition (ii) is their condition for one action, and Theorem 1 with all positions solved settles that case. The definition was read only from a garbled scan. Next: read Definitions 3.1 and 3.2 on paper. For several action names Theorem 1 does not apply directly, because of the example with two buttons, whose pile is not live. For piles in which every reachable position can be reached from every other, a proof attempt looked promising but was not finished. The gap is a reading that is finite on one part and infinite on another.
- **Smallest counterexamples in the table.** They were found by hand. Next: list all puzzles with at most four positions, group them by level and compare features.
- **Stretched level.** Prime parts and depth there were not studied. Guess: the longest chain of positions in which each can reach the next but not return, up to stretched equality, is the kept form of depth. Next: prove that it depends only on the stretched type and check whether loop keeping keeps it.
- **Least loops with idle moves.** With idle moves only a lower bound by half-loops was sketched: for a core that is not empty, loops of H without idle moves plus half the number of idle positions. It was not proved and is not always reached. Next: compute the least loop number for small H.
- **Size of the fair form of Hanoi.** Computed 2, 4, 9, 23, 64 for 1 to 5 discs. This fits 1 plus the sum of (3^k + 1)/2 for k from 0 to n - 1. Not proved. Next: count positions equal to their mirror.
- **Which four-peg towers are prime?** Two discs give three switches, three discs are prime. Four or more were not run.
- **A general factoring tool.** `lab/kept_features.py` splits any puzzle that meets (i) and (ii). It rebuilds the puzzle in every case tried, and its running time was not analysed. The search programs are in `handoff/open-questions/raw-algorithms/partial/features/`.

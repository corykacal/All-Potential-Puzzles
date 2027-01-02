# To file: separate_worlds

Files: `research/separate_worlds.md` to `research/bars/`, `lab/separate_worlds.py`, `lab/test_separate_worlds.py`,
`lab/separate_worlds_search.cpp` to `lab/`, `proofs/SeparateWorlds.lean` to `proofs/` (needs PairGates, LongPlays; 26 theorems audited, no nonstandard axioms).

## (a) index/theorems.md

### separate_worlds
- status: lean
- where: proofs/SeparateWorlds.lean `pieces_le_even` `pieces_reached` `pieces_le`; research/bars/separate_worlds.md; lab/test_separate_worlds.py
- says: Bars that object only in pairs and have at most 2h places fall into at most h^n * 2^(n/2) separate pieces (n/2 rounded down), and from two bars on this number is reached by poses in which no bar can move. With two places per bar the largest number of pieces is 2^(n/2).
- limits: Moves of one bar by one place. An even number of places.
- for: M bound

### waiting_ring
- status: lean
- where: proofs/SeparateWorlds.lean `split_ring` `ring_splits` `split_iff` `names`; research/bars/separate_worlds.md
- says: With two places per bar two legal poses are joined by a play or some of the bars that differ form a ring of at most n contacts in which every bar waits for the next, never both. Poses are apart exactly if they differ on a tied bar, and at most n/2 bars name the piece.
- limits: Two places. That a ring can need all n contacts is a written proof.
- for: M bound
- needs: separate_worlds

### odd_worlds
- status: written
- where: research/bars/separate_worlds.md; lab/test_separate_worlds.py
- says: For an odd number k of places the largest number of pieces is (k+1)/2, (k^2+1)/2, (k+1)(k^2+1)/4 and ((k^2+1)/2)^2 for one, two, three and four bars, reached by pairs of bars on a chessboard. In general it is at most (1+(k-1)/sqrt 2)^n.
- limits: Open for five or more bars.
- for: M bound

### look_alike_worlds
- status: written
- where: research/bars/separate_worlds.md; lab/test_separate_worlds.py; lab/separate_worlds_search.cpp
- says: With two places at least two bars never move when the goal is in another piece. With three places and two or more bars every bar can move at once and visit all its places although the goal is in another piece. Ten poses of three bars with three places show every allowed pair of places and force an eleventh legal pose that cannot be reached.
- for: M O example

### wrong_assembly_share
- status: written
- where: research/bars/separate_worlds.md; lab/test_separate_worlds.py
- says: The largest share of legal poses from which a goal is out of reach is 1-1/M with M = k^n - k^(n-1) - k^(n-2) + (k-1)^(n-1), for n at least 2 bars with k at least 2 places. For k=2 this is M = 2^(n-2)+1.
- for: M bound example

## (b) index/lean.csv

SeparateWorlds,pieces_le pieces_le_even pieces_reached split_ring split_iff names,Bars with at most 2h places and rules on pairs have at most h^n*2^(n/2) separate pieces and this is reached; with two places a ring of at most n waiting bars explains every separation and at most n/2 bars name the piece,PairGates LongPlays,M bound

## (c) research/families.csv

separate_worlds,Most separate pieces,bars/separate_worlds.md,Any even number of places,motion,n bars with at most 2h places and rules on pairs,move one bar by one place,all bar places,reach another piece,number of pieces,lean,at most h^n*2^floor(n/2) pieces and this is reached by chessboard pairs,for odd numbers of places exact only up to four bars and that part is a written proof,greedy_bars long_play_bound
waiting_ring,A ring of waiting bars,bars/separate_worlds.md,Two places,motion,n bars with two places,move one bar,all bar places,explain why a pose is out of reach,contacts in the explanation,lean,a play exists or a ring of at most n contacts rules it out,the example that needs all n contacts is written and two places only,greedy_bars
three_coin_secret,Ten poses force an eleventh,bars/separate_worlds.md,Try it with three coins,motion,three coins with three places and six forbidden pairs,move one coin by one place,all places,bring all coins out,none,census,every allowed pair of places is seen on a tree of ten poses and all out is legal but out of reach,nothing is built,separate_worlds
equal_halves,Two halves that look alike,bars/separate_worlds.md,Two equal halves,motion,four coins with three places,move one coin by one place,all places,reach the other half,none,census,two pieces of eleven poses and every coin visits all its places in both,pairs of coins can still tell the halves apart,separate_worlds
wrong_assembly,Share of wrong assemblies,bars/separate_worlds.md,Putting it together wrongly,motion,n bars with k places and rules on pairs,move one bar by one place,all bar places,reach the goal from a random legal pose,share of hopeless poses,proof,at most 1-1/M with M=k^n-k^(n-1)-k^(n-2)+(k-1)^(n-1) and this is reached,counts poses and not ways of inserting parts,separate_worlds

## (d) index/known.md

### two_literal_components
- cite: Pitman, Random 2-SAT solution components and a fitness landscape, DMTCS 2011, https://dmtcs.episciences.org/534/pdf
- says: Two solutions of a formula with two literals per clause are joined by single changes exactly if they differ in no nontrivial strong component of the implication graph (Corollary 9). With k complementary pairs of such components there are at most 2^k components (Theorem 10). In sparse random formulas the number is about 2 to a Poisson variable (Theorem 1).
- read: statements, through a digest
- gives: The description behind waiting_ring. No bound in the number of variables and nothing for more than two values.
- for: M bound
- where: research/bars/separate_worlds.md

## (e) research/README.md, topic table

| How many separate worlds can one machine have? | [Separate worlds](bars/separate_worlds.md) · [Lean](../proofs/SeparateWorlds.lean) · [Checker](../lab/test_separate_worlds.py) |

## (f) research/open_questions.md

| [Separate pieces with an odd number of places](bars/separate_worlds.md) | For even k the largest number of pieces is (k/2)^n times 2^(n/2). For odd k pairs of bars on a chessboard are best for up to four bars. For three places and five bars the number is between 50 and 58. | (M bound) Prove that chessboard pairs are best for all n. Weights on boxes with at most two places per bar are not enough from five bars on. |
| [Two pieces that both show every allowed pair](bars/separate_worlds.md) | One piece can show every allowed pair of places while another exists, already with three bars of three places. There the other piece is a single pose. | (M O) Find a machine in which two pieces both show every allowed pair, or prove that there is none. Three bars of three places have none. |

## (g) index/dead_ends.md

### small_boxes_for_odd_places
- tried: Prove the exact number of pieces for an odd number of places by weights on boxes with at most two places per bar.
- why: The best symmetric weights give 58 for five bars of three places and 141 for six, while the best known machines have 50 and 125. Adding boxes in which some bars keep all three places gives nothing better.
- where: research/bars/separate_worlds.md
- instead: The weights are exact for two and four bars. For three bars they become exact after counting empty lines, as in the note. Look for the same kind of repair for five bars.
- for: M bound

## (h) index/plain_words.md

Words such as "put together wrongly", "unsolvable half", "fifteen puzzle" can point to separate_worlds, look_alike_worlds, wrong_assembly_share.

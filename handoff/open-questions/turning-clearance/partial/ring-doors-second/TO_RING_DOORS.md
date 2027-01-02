# Ring doors: working notes (superseded by NOTES.md, which corrects one reduction)

**The statement as it stands in the row is false in general.** 48 of 362 is right for the six layouts
(6,2),(7,2),(7,3),(8,2),(8,3),(10,3) (both rings alike; ring length, second crossing). On other layouts
"both doors at one crossing" can fail. Counts: a-2 bells, b-2 mushrooms, 2 pins.

Coordinates: both doors at crossing c. p = steps in ring A from c THROUGH its door to the other crossing d.
q = the same in ring B. So 1 <= p <= a-1, 1 <= q <= b-1, and p=1 means the door edge joins c and d.

Exact pattern in every case with up to 400,000 states (a+b <= 15): some mix is unsolvable iff
1. 2p = a and 2q <= b, or 2q = b and 2p <= a;   (a locked pair, proof below)
2. p = 1 and gcd(b,q) > 1, or q = 1 and gcd(a,p) > 1;   (a locked full class mod the gcd)
3. a = b = 4 with adjacent crossings (the known 120-of-720 exception).

Proof of 1 (any supply with at least two pegs that B's door refuses): take a = 2p. Two bells at A-places h, h+p
(opposite), or in B at heights (b-t, q-t), 0<=t<=q-1, always move together: at (c,d) B+ is blocked by the bell
at c, B- carries both into B, and stops when the second one reaches the far side of B's door. Since 2q<=b the
first has not yet reached d. So the number of such pairs never changes, whatever the other pegs are.
Proof of 2: p=1, g=gcd(b,q)>1. The b/g mushrooms that fill a class mod g of B stay a full class: when it is the
class of c and d, both ends of A's door are mushrooms, so A is stuck; otherwise A does not touch it.
Without doors at a common crossing: two mushrooms at A's door and two bells at B's door, nothing moves.

## Update: exact criterion for all supplies, and a structure that may finish your proof
Supply: al bells, be mushrooms, pi pins (al+be+pi = a+b-2). Checked on all 12,578 boards with a+b<=13 and at most 20,000 states.
In the range al<=a-1, be<=b-1, pi>=1 (this contains every board that has a solved arrangement) all mixes are
solvable iff none of these holds, with no exception left:
 1. 2p=a and 2q=b   (opposite stays opposite, true even without doors)
 2. 2p=a, 2q<b, al>=2;  or 2q=b, 2p<a, be>=2
 3. p=1, G=gcd(b,q)>1, be>=b/G;  or q=1, F=gcd(a,p)>1, al>=a/F
 4. a=b=4, p and q odd, al=be=pi=2
Outside that range: al>=a+1 (or al>=a with q=1) is always bad: fill A with bells and put one more behind B's door.

Reduction: recolour pins as bells or mushrooms until al=a-1, be=b-2, pi=1. That only forbids moves, and when p,q>=2 and
neither half condition holds no lock depends on the supply. In this supply the arrangements with no mushroom in A
are one orbit of ring A. So it is enough to show: from every arrangement all mushrooms can leave A.

Structure of forced forward play (bell at c: A+, mushroom at c: B+). After the first laps A-places 1..p-1 hold no
mushroom and B-places 1..q-1 no bell, so the peg at d has the type of the last move. Write the moves as a word in A,B.
Then: letter after the n-th A = letter before the (n-u)-th A, u=a-p-1; same for B with v=b-q-1.
Hence run ends = run starts + u, and the lengths of the A-runs are periodic with K consecutive runs adding to a-p,
the B-runs with L consecutive runs adding to b-q. Every limit cycle without pins is such a pair of cyclic
compositions. A pin is a letter you may choose each time it reaches c. Flipping it at the edge of a run moves the edge;
flipping a run of length 1 removes a pair of runs. Goal: no B-run left.

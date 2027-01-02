# on_rails: what is known so far (construction side)

Main finding (computed on small cases, general proof still to be written): EXCHANGES HELP.
Let G be any puzzle on n ordinary states plus 2L "hubs", each hub joined to every ordinary state, no moves between hubs.
For a tube width g: r = g//2+1, D = bitlength(g*g), L = r*r*(2^D-1) levels, q = n/g tubes.
Three bars with max( 12g+15+q(7+D)-1 , L(8g+12)-1 ) places are G. With g ~ n^(1/6) this is O(n^(5/6) log n), and L = O(n^(2/3)).
On rails (argument of Theorem 2 of on_rails.md, weight 2^(-3 loops), M = n(n-1)/2 free pairs) the same family needs about 0.168 n places.
So the exponent for this family lies in [2/3, 5/6], and below 1.

How: a tube is a thick tooth 5 x length x (4g+5). Its inside is the hub of that layer, g lanes run on its surface. A lane may cross over the
top edge (or around the bottom edge) from front to back; that turns the cyclic order of the lanes, so any chosen lane can be brought to the
top front edge where a post waits. So one post can serve ANY pair of lanes (a in tube u, b in tube v), and only the NUMBER of moves between
tubes u and v has to be stored in the contacts (binary digits: knob column i opens 2^i posts). That needs (n/g)^2 log g bits instead of n^2/2.
Neighbouring open posts need distance 4g, hence residues mod r, hence r^2 as many levels. Lanes of one tube in consecutive layers are
joined by single vertical wires (all lanes pass the top edge one after another in a wire zone), so every layer may have its own hub.

Files: lab/swap_bars.py (builder), lab/test_swap_bars.py (checker to be finished; draft t.py checked stations/corridors connected, Euler number 1,
no cavities, right multigraph, for (g,q) = (1,3),(2,1),(2,2),(2,3),(3,2)).

Failed: K_9 as an exact partition of the 3x3x3 mesh (5 places): UNSAT (SAT, 22 s). Rank fits but no partition.
Next: proof, K_n with fewer than n places (mesh 4x4x5 -> K_16 on 9 places, 4x5x5 -> K_18 on 9, 6x6x6 -> K_27 on 11 have the right rank),
all puzzles without hubs.

## Plan for ALL puzzles on n states (no hubs), giving O(n^(5/6) log n) for everything (design complete on paper, being built)
1. Tube theorem (snakes). Replace "one hub per layer + wires" by one long snake per tube: the tooth of layer j turns in a wide end zone (4g+8 rows,
   trunk columns q0 q1 q2 that are open at the mid levels, pairs q-q, q-k closed) into layer j+1. In the turn all lanes lie on the back, so names reverse on
   alternate layers. Then a tube is ONE ball: a star (medium p; at most g lanes), and every a|p skin is one disc. Any list of at most (g+1)^2 posts between
   x-tube u and y-tube v, each joining any state of u to any state of v, can be asked for; only their number enters the contacts (binary digits).
2. Cover G by stars. Greedy C_x: vertices with >= g not yet x-dominated neighbours; then C_y from the rest in the same way. |C_x|,|C_y| <= n/g.
   U1 = not x-dominated, U2 = not y-dominated. Every vertex has < g neighbours in U1; every vertex outside C_x has < g in U2.
   x-stars: c in C_x with its lanes outside C; y-stars likewise; centres get a single tube (no lanes) in the other direction.
   Copies of one state are joined by posts a-a (contraction). All edges with an x-copy and a y-copy are posts.
   Left: edges at O = U1 \ C and edges inside X = U2 \ U1: at most 3ng, sparse.
3. Sparse edges go through a switchboard on rails: L x T vertical wires (x_j, y_v), one from each level j and terminal row of tube u (dead ends are free), then
   any permutation of an a x b array of wires = rows, columns, rows (Koenig), each by Benes stages i -> i or i xor 2^s, one contact bit per
   (stage, wire, row). Block types t s r alpha mu beta gamma g. Length O((a+b) log). States of O are intervals of wires at the top.
   Side result: any puzzle with m moves runs ON RAILS with O(sqrt(m) log m) places.
4. Sizes: x,y about 4(n/g)(9+2 log g), z about (g^2/4)(2 g^2)(8g+12); g = n^(1/6).

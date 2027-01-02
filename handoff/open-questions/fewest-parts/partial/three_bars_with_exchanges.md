# Three bars when moves may be exchanged

Question: three bars of at most ℓ places each, and every puzzle on n states may choose its own stations. On rails, where no two moves can be exchanged, ℓ must grow like n. Counting poses gives only n^(2/3). **Exchanges help. For one family of puzzles, O(n^(5/6) log n) places suffice where machines on rails need about 0.168n.** Status: computed for small cases, the general proof is not written. The true exponent for this family lies between 2/3 and 5/6.

## The family

G is any puzzle on n ordinary states plus 2L hubs. Each hub is joined to every ordinary state, and hubs are not joined to each other. For a tube width g let r = ⌊g/2⌋ + 1, D the bit length of g², L = r²(2^D − 1) levels and q = n/g tubes. Three bars with max(12g + 15 + q(7 + D) − 1, L(8g + 12) − 1) places are G. With g near n^(1/6) this is O(n^(5/6) log n), and L = O(n^(2/3)).

*How.* A tube is a thick tooth of 5 × length × (4g + 5) poses. Its inside is the hub of that layer, and g lanes run on its surface. A lane may cross over the top edge or around the bottom edge from front to back. That turns the cyclic order of the lanes, so any chosen lane can be brought to the top front edge, where a post waits. So one post can serve any pair of lanes, and the contacts store only the number of moves between two tubes, in binary digits. That needs (n/g)² log g bits instead of n²/2. Open posts need distance 4g, hence residues modulo r and r² times as many levels. Lanes of one tube in consecutive layers are joined by single vertical wires, so every layer may have its own hub.

[swap_bars.py](../lab/swap_bars.py) builds the machines. [test_swap_bars.py](../lab/test_swap_bars.py) checks that stations and corridors are connected, have Euler number 1 and no cavities, and that the moves are the right ones. It passed for (g, q) = (1,3), (2,1), (2,2) and (3,2), the last one with two million poses.

## Partial work: every puzzle, without hubs (draft)

Aim: O(n^(5/6) log n) places for every puzzle on n states. The program `raw/on_rails/lane_bars.py` builds such machines. One example with 8 states and 17 moves passed its checker, with 169, 524 and 323 places. So the design works in one case, far from any saving. There is no proof.

1. *Snakes.* In place of one hub per layer, use one long snake per tube. The tooth of layer j turns in a wide end zone into layer j + 1. In the turn all lanes lie on the back, so names reverse on alternate layers. Then a tube is one ball, a star with a center and at most g lanes. Any list of at most (g + 1)² posts between two tubes can be asked for.
2. *Stars.* Cover the puzzle greedily by stars of at least g new neighbors, once for each direction. There are at most n/g centers each time. What is left has at most about 3ng moves.
3. *Switchboard.* The remaining moves go through vertical wires and a permutation network, rows, columns, rows, with one contact bit per stage, wire and row. Side result (draft): any puzzle with m moves runs on rails with O(√m log m) places.
4. *Sizes.* Two bars of about 4(n/g)(9 + 2 log g), one of about (g²/4)(2g²)(8g + 12), and g = n^(1/6).

## What cannot give a better lower bound (written sketch)

The idea was to push every corridor to a wall of a single bar and to count O(ℓ²) wall pieces. It **fails**. Let two bars never stand at odd places together. The legal poses are then the points and edge midpoints of a cubic grid with (ℓ+1)/2 points per side. Contracting a set of spaced edges gives 2^Ω(ℓ³) pairwise different puzzles from one set of contacts. So counting contacts times decompositions never beats n^(2/3). Without the pair form of the contacts every puzzle on n states fits in O(n^(2/3)) places, because the complete graph is a minor of such a grid ([Wood, arXiv 0711.1189](https://arxiv.org/abs/0711.1189), Proposition 4.2). So any better lower bound has to use that contacts concern only two bars.

## Small cases

K_9 as an exact partition of the 3 × 3 × 3 mesh, five places per bar, is impossible (one SAT run, 22 seconds, `raw/on_rails/grid.py`).

## Next

Write the proof for the family with hubs as `research/bars/swap_bars.md`. Then look for a complete puzzle with fewer than n places. The meshes 4 × 4 × 5 for 16 states on 9 places and 6 × 6 × 6 for 27 states on 11 places have the right rank.

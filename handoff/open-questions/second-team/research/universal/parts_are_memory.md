# Parts are memory: moving parts, housing size and number of positions

Status of this note: plan only. The marks in the list below say what was aimed at. None of these proofs is written down here, and there is no Lean file and no program. Treat all five points as unchecked.

## The question

An abstract finite puzzle is a finite set of positions with moves between them, a start and a goal. A puzzle is reversible when every move can be undone.

One moving part is already enough for every finite reversible puzzle if the housing may grow with the number of positions. A ball in a maze of N rooms joined by M tunnels, built without crossings in space, is the puzzle: the rooms are the positions and the tunnels are the moves. So a universal theorem says nothing about the number of parts unless it also limits the size of the housing. The real content is a trade-off between three numbers:

- k, the number of moving parts,
- s, the size of the description of the housing and the parts,
- N, the number of positions that the player can see.

Short answer (the rest of the note makes it precise):

1. Upper bound. With k rigid parts that move freely in space (every pose in the group of rigid motions), the smallest graph that shows the same plays has at most s^(c k) nodes, with an explicit constant c. So log N is at most c k log s. (written proof, using a cited bound from real algebraic geometry)
2. Lower bound. k parts with s poses each give s^k positions, for example k balls in k separate mazes. More: every puzzle on k coordinates with s values each, whose rules are lists of allowed pairs of coordinates, is played exactly by k sliders and a housing of size about k^2 s^2. (written proof, computed checks)
3. So log N = Theta(k log s) for the largest puzzles: a part is a pointer, a memory of about log s bits. For a fixed number of parts and a housing of polynomial size, the puzzles that can be played are exactly the puzzles with a polynomial number of positions.
4. Counting. Almost every puzzle with N positions needs about N^2/2 bits of description, however many parts are used. (Lean-accepted for the core count)
5. One long key. A single loose part with a complicated shape inside a fixed housing of a few simple walls can carry the whole puzzle, by changing the frame. (written proof for planar mazes; draft for all graphs)

## Next step

Write out points 1 to 3, then the count of point 4.

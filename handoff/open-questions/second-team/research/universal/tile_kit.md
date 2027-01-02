# A tile kit for every reversible puzzle (draft)

Status of this file: draft. It holds the plan and calculations done by hand. There is no Lean file and no compiler. A numeric search for the chamber of the second tile found shapes with a spare room of at most 0.02 of a coin radius, which is too little for a print. So the second tile does not exist yet, and without it the kit is not universal.

## The object

Take a flat tray that is covered by a square grid of tiles. In units where a coin has radius 100, a tile has side 280. Each tile corner carries a square post of side 78. Each tile centre carries a round pin of radius 9. Identical coins of radius 100 lie in the tray under a glass cover. A coin sits in the gap between two neighbouring posts, so it sits on an edge between two tiles. It can slide a little towards one tile or towards the other. The pins stop it at both ends. Its centre stays between 109 and 171 from each of the two tile centres (up to the sideways play of 1), so its stroke is about 62.

Call a coin "in" a tile when its centre lies on that tile's side of the edge or exactly on the edge. Then every coin is in at least one of its two tiles at every moment.

**Rule of the plain tile (written proof, exact numbers).** A coin on a vertical side and a coin on a horizontal side of the same tile are never both in the tile. Both in would put the two centres at a distance of at most sqrt(2) * (140 + 1) = 199.41 < 200, and two coins of radius 100 cannot be that close. Two coins on opposite sides never touch, because their centres are at least 218 apart. A coin at 110 from the tile centre and a perpendicular coin at 170 from the tile centre have distance sqrt(110^2 + 170^2) = 202.48 > 200, so the intended states are possible.

So a plain tile with coins on two perpendicular sides is a wire that turns. With coins on three sides it is a fork: if the single coin comes in, the two opposite coins must both be out. Without coins it is blank. One tile does three jobs, and the placement of coins selects the job.

**The second tile, "choice".** It holds one extra coin in a chamber with three corners. Three coins reach in from outside. The chamber coin always stands in the way of at least one of them, so the three are never all in. It can change from any corner to any other corner while the third outside coin stays in. Dimensions are being computed.

## Why a second tile is needed (written proof, draft)

Suppose every ball has its own track, every track is a segment or a tree such as a Y, and two balls only disturb each other when each is at an END of its own track. Then the kit is not universal. Each such contact forbids a product of two half-trees. A tree with its middle-point (median) operation keeps every half-tree, so the set of allowed placements is closed under the coordinatewise median. Relations closed under median are exactly those given by conditions on pairs. Hence "at least one of three" can never be built, no matter how many hidden balls are used, and a Y with one ball is never a clause. The reason in plain words: the ball can always retreat to the middle of its Y, where it disturbs nobody. A chamber (a triangle or a ring) repairs this, because there the three zones cover the whole track and each pair of zones still joins directly.

## Why a tube filled with balls is not enough (written proof, draft)

With fixed tiles of positive clearance, each tile adds a fixed amount of slack. A tube with n tiles has n times that slack, and when the total passes one stroke the far end need not move. So a hydraulic wire of fixed tiles works only up to a fixed length. In the tray above, the turn between two strokes at a right angle restores the signal: a coin that is half way in already forces its neighbour more than half way out. So wires of any length work with the same tiles.

## In space

The same rule holds with balls and cubes: a cube of half side 140 with six ball slots, one through each face. Perpendicular slots exclude each other, opposite slots do not touch. Wires can pass over each other, so no crossing gadget is needed. Plan: two cube types.

## Still to do

Exact chamber dimensions, the flat crossing, the compiler, the check by program, the Lean file, and the single periodic tray that contains both tiles, so that only the placement of the coins is the puzzle.

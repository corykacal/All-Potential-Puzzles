# Torn programs beat every mixture of integer rules for the gears (2,3,4)

DRAFT, unfinished. The final text will replace this file.

Findings so far for the kernel generator (2,3,4) of [the gear note](drive_opt.md).

* One straight loop, the one lifted by (1,1,2), forces the factor sqrt(174/5) = 5.89915... (written: its shortest integer lift has squared length 6 and its free squared length is 6 - 169/29 = 5/29).
* The best mixture of integer right inverses has value 5.917199700320... (numerical optimum of a linear program, three active rules with Bezout vectors (-1,1,0), (1,1,-1), (0,-1,1)).
* These do not meet, and the mixture of integer right inverses is NOT optimal. At the optimal pair of test directions of the linear program a repeatable program that is affine on a cell of the torus and torn along the cell boundary has mean cost about 5.856 and about 5.80 after smoothing, below 5.917. So the exact value is strictly below 5.917199, and a compactness argument puts it strictly above sqrt(174/5). (draft)

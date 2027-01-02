# How many turns can a ring of moons need?

At most **4n - 5** for n moons. This is proved below when at most two moons are two-sided, and computed for every ring of 4, 5 and 6 moons with six click places (11, 15 and 19 turns, all sets solved). The proof has had no second reading. For seven and eight moons a search found sets that need 23 and 27 turns, and none that needs more.

A moon is **two-sided** if some place of it shows both neighbours a bite at once. All others are one-sided. One turn is any number of clicks of one moon. Between two neighbours at least one must show the other a bite, and a moon turns only while both neighbours show it one.

**A row of one-sided moons holds one gap.** Call a moon + if it shows its right neighbour a bite, and - if it shows its left neighbour one. A - needs a - on its right, and a + needs a + on its left. So a row always reads + + + - - -, with at most one moon in the middle that shows neither. Only the moons beside this gap can turn, and a turn moves the gap by one place. A moon that the gap passes may take any place of its new side, so passing is also what puts a bite toward the lid.

**A two-sided moon turns only at its own corner.** It is free only when the row on its right is all - and the row on its left is all +, so both gaps lie beside it. With no two-sided moon nothing can ever turn. With one, that moon never turns, and the gap needs to go along the row of n - 1 moons at most twice.

**Two two-sided moons, A and B.** They leave n - 2 one-sided moons. A turns only when both gaps are at A, and B only when both are at B. Going from one corner to the other takes n - 2 turns and passes every moon, so each of them can take any place of its new side on the way.

1. Take a shortest solution and list the turns of A and B in order. If the list has both letters, then between two corners every other moon is set anew. So several turns of A in a row can be made one.
2. Say the list ends B, A, B, A. Give B its last place at the first of these four. The walk to A that follows is still possible, for A stands as it did then, and B stands as it does on the last walk. At A, give A its last place. Two turns and two walks are saved, so the list has at most three letters.
3. Three letters give at most four walks: to the first corner, two between corners, and one to the solved place. That is 4(n - 2) + 3 = 4n - 5.
4. If only A turns, it turns at most twice, with one walk out and back in between for moons that need another place. That is at most 4(n - 2) + 2. If neither turns, each gap needs at most two walks.

With three or more two-sided moons there are more gaps and more freedom, and the computed rings need fewer turns. That part is not proved for all n. `test.js` solves every set of a ring of four:

| Two-sided moons | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| Most turns | 0 | 5 | 11 | 9 | 7 |

The entry `corner_contacts` of [the theorem index](../../../index/theorems.md) says the rest: one-sided moons alone are bars whose contacts block only a corner, where every legal step toward the goal is safe. All the depth of Moonlock comes from its two-sided moons.

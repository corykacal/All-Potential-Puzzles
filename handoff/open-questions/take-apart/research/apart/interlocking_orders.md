# Interlocking puzzles without a frame

Status: Lean accepts the chain law (`on_line` and `reached` in [Interlock.lean](../../proofs/Interlock.lean)). The rest is a plan with written arguments. What is checked by a program or by Lean is said at each claim. Claims without such a remark are written arguments.

## Model

Parts are connected solids made of unit cubes. They slide by whole cubes and never turn. A step moves a group of the present parts by one cube. Nothing holds the puzzle, so moving a group is the same as moving all other parts the other way. Only places relative to each other count. A part is gone when it is wholly outside the cube or box that the assembled puzzle fills, measured from the part that is left last.

A **key chain** with parts 1, 2, ..., n: with parts 1, ..., i-1 gone, only part i can move against the rest, and it leaves by one straight pull. The order is **forced in the whole play** if in every state that can be reached before part i is gone the parts i+1, ..., n have not moved against each other.

## The chain law

Let part i leave along the direction a(i) and let T(i) be the number of steps until it is gone. Suppose that for each i < n and each t = 0, ..., T(i)-1, with part i pulled out t steps and the parts after it at home,

1. part i touches the later parts on both sides along the two axes other than its exit axis, and at t = 0 also behind it,
2. for i < n-1, part i+1 has part i directly in front of it in the direction a(i+1), and part i has one of the parts i+2, ..., n directly in front of it in the direction a(i+1).

Then the order is forced in the whole play, and the states that can be reached form one line.

Proof. Go backwards from i = n-1. Assume that with the parts 1, ..., i gone and the others at home the only groups that can step are part i+1 in the direction a(i+1) and, the other way, its complement. Put part i back, pulled out t steps. Let a group G step in direction d. We may replace G by its complement and d by -d. On the later parts G is empty, everything, only part i+1, or everything but i+1. In the first two cases only part i moves against the rest, and rule 1 leaves the exit axis. In the other two cases part i+1 moves in the direction a(i+1) against the parts after it. If part i stays behind, the first contact of rule 2 stops part i+1. If part i goes along, the second contact stops part i. So the later parts stay at home until part i is gone.

Consecutive parts leave along different axes. If a(i+1) = a(i), part i cannot be stopped in that direction. If a(i+1) = -a(i), part i+1 has part i in front of it, so part i has part i+1 in front of it in its own exit direction.

## The law of taking apart without a frame (idea and partial proof)

Two groups are **apart** when a flat plane along the grid fits between them. From then on they are two separate puzzles. A play from home splits the set of parts into blocks. Let F be the family of partitions that can be reached.

* The partition with one block is in F.
* If p and q are in F and A is a block of p, then cutting A by q and leaving the other blocks of p alone gives a member of F. Proof: play p, run the own share of each block backwards to its home, then play q with the block A only.
* Each member of F other than the first comes from a member by cutting one block in two, because one step cannot separate three groups at once.

If the parts leave one at a time and O is the family of sets that can be gone, this says: O is an antimatroid (every nonempty member has a part whose removal leaves a member, and unions are members), and when two parts are left and one may leave, the other may leave.

Open: which of these families come from connected solids in space. Contact places act like edges of a graph in space. Six parts that touch pairwise and stay in contact contain two linked triangles (Conway and Gordon 1983, Sachs 1983), and two linked groups of three cannot be pulled apart as rigid groups.

## Filled cubes (plan)

`lab/apart/interlock_check.py` builds the chain below and plays all its states. In its range every cube gives a single line of states. The general proof for all sizes is unfinished in Lean.

Put the chain along one edge of the cube. Odd parts leave up, even parts leave sideways, and the last part is all the rest of the cube. A merged tail is again a last part, so a chain with n parts gives chains with fewer parts when the tail is connected.

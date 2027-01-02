# One pass reads the product of two quaternion groups

**Two fixed permutations $X,Y$ of 264 slots return all 64 elements of $Q_8\times Q_8$ in one pass, each at its own length $t$:**

$$D(t)=X^tY^tZ^t,\qquad Z=(XY)^{-1}.$$

**The 64 answers are different and multiply exactly as the group elements do.** The finite part is [proved in Lean](../../proofs/TwoQuaternions.lean). This is the definition used in [finite tables in one pass](pass_gap.md), so $Q_8\times Q_8$ has such a table.

**With the smaller tables below, every group with at most 26 elements has an explicit table in one pass.** The first groups without an explicit table here are the two nonabelian groups of order 27.

The question "Every finite answer group in one pass at selected addresses?" had this product as its next test: confirm the table on 264 slots against the definition. That test is settled, positively. The question itself is answered with yes by [a general theorem](every_group.md), which gives no slots to write down. The tables here can be run.

## The terms that have to be met

1. The same two controls serve every request, and the three powers share one length $t$. The rightmost factor acts first.
2. Each group element gets a length of our choice. Other lengths may return other things.
3. The whole permutation is read. The answers must form a faithful copy of the group, products included.

A reading at length $t$ costs $4t$ moves with inverses, and undoing the moves resets the slots.

## Two blocks

The slots fall into two blocks that never mix. In each block the controls are matrices of determinant one modulo a prime $p$. Here $(a\,b\,/\,c\,d)$ lists the two rows.

| | Block 1 | Block 2 |
|---|---|---|
| $p$ | 23 | 53 |
| $X$ | (6 7 / 22 22) | (27 39 / 52 30) |
| $Y$ | (1 22 / 0 1) | (1 30 / 0 1) |
| $Z$ | (0 22 / 1 6) | (0 52 / 1 27) |
| orders of $X,Y,Z$ | 8, 23, 11 | 9, 53, 26 |
| sign period $T$ | $1012=4\cdot 11\cdot 23$ | $6201=9\cdot 13\cdot 53$ |
| $i$ | (11 21 / 15 12) | (19 37 / 16 34) |
| $j$ | (16 17 / 16 7) | (50 40 / 13 3) |
| $k=ij$ | (6 12 / 18 17) | (0 23 / 23 0) |

In both blocks $i^2=j^2=k^2=ijk=-1$, so $\pm1,\pm i,\pm j,\pm k$ form a copy of $Q_8$.

**Slots.** Block 1 has the nonzero columns modulo 23, where two columns count as one slot if they differ by a factor of order dividing 11. That gives $(23^2-1)/11=48$ slots. Block 2 uses factors of order dividing 13 and has $(53^2-1)/13=216$ slots. A matrix of determinant one that fixes every slot has every column as an eigenvector, so it is $1$ or $-1$. The factor $-1$ has order two and is not among the allowed ones, so $-1$ moves every slot. Hence different matrices give different permutations.

**Periods.** At $t=T$ the powers are $X^T=-1$, $Y^T=Z^T=1$ in block 1 and $X^T=Y^T=1$, $Z^T=-1$ in block 2. Signs commute with everything, so in each block

$$D(t+T)=-D(t),\qquad D(t+2T)=D(t).$$

The full periods are $2\cdot1012=2024$ and $2\cdot6201=12402$.

**Local addresses.** The following even lengths return the units. Each entry is one identity between two by two matrices.

| Answer | $1$ | $i$ | $j$ | $k$ | $-1$ | $-i$ | $-j$ | $-k$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Block 1, modulo 2024 | 0 | 38 | 544 | 506 | 1012 | 1050 | 1556 | 1518 |
| Block 2, modulo 12402 | 0 | 744 | 7474 | 6730 | 6202 | 1324 | 1272 | 6150 |

## Why the two answers can be chosen independently

The full periods $2024=2^3\cdot11\cdot23$ and $12402=2\cdot3^2\cdot13\cdot53$ have greatest common divisor 2. All sixteen local addresses are even. So for every pair of local addresses $t_1,t_2$ the Chinese remainder theorem gives a length with

$$t\equiv t_1\pmod{2024},\qquad t\equiv t_2\pmod{12402},$$

and it is unique modulo $2024\cdot12402/2=12{,}550{,}824$. Explicitly

$$t=2\left(\left(3453957\,\tfrac{t_1}{2}+2821456\,\tfrac{t_2}{2}\right)\bmod 6275412\right).$$

At this length block 1 shows the first factor and block 2 the second. The answers for $(a,b)$ and $(c,d)$ therefore compose to the answer for $(ac,bd)$, and all 64 are different. This proves the theorem. Some of the lengths are

| Request | $(1,1)$ | $(-k,i)$ | $(-1,-k)$ | $(i,-i)$ | $(i,j)$ | $(1,j)$ |
|---|---:|---:|---:|---:|---:|---:|
| Length | 0 | 37950 | 440220 | 1204318 | 1644538 | 2177824 |

**Where the freedom comes from.** In either block the answer $1$ occurs only at lengths $0,1$ modulo $2T$, and $-1$ only at $T,T+1$. Suppose every $T$ were even. Then $t$ has the same parity as the chosen place $e\in\{0,1\}$ in every block, so $e$ is shared. A length for $(-1,1)$ makes $t-e$ an odd multiple of $T_1$ and an even multiple of $T_2$, so $T_1$ contains more factors 2 than $T_2$. A length for $(1,-1)$ says the opposite. This is the obstruction in [the exclusion for controls of full order](pass_gap.md#why-no-other-groups-occur-here). Here $X$ in both blocks and $Z$ in block 2 have smaller order than is assumed there, and $T_2=6201$ is odd. So $-1$ occurs in block 2 at the even length $T_2+1=6202$, and both requests fit: $(-1,1)$ at $t\equiv1012$ and $0$, $(1,-1)$ at $t\equiv0$ and $6202$.

The same step serves more factors. Given $r$ blocks whose numbers $T$ are pairwise coprime, each with even addresses for all eight units, one pass reads $Q_8^r$. Two blocks are given here.

## Merging the sign with a clock

A **clock** of $n$ has two rows of $n$ slots. Both controls exchange the rows. $X$ adds 1 on the way from row 1 to row 2 and nothing on the way back, and $Y$ adds nothing. Then $X^2$ adds 1 in both rows, $Y^2$ is the identity, and $XY$ adds nothing in row 1 and 1 in row 2. So $D(2j)$ adds $j$ in row 1 and $-j$ in row 2.

**Lemma.** Take a matrix block for which the least $T$ with $X^T,Y^T,Z^T\in\{1,-1\}$ is odd. Let $B$ be a group of its matrices that contains $-1$, each occurring up to sign at some length. Let $n$ be even and prime to $T$. Then one pass reads the group $(\mathbb Z/n\times B)/\langle(n/2,-1)\rangle$.

*Proof.* The slots are pairs of a clock slot and a column slot, where a half turn of the clock together with a sign change of the column gives the same slot. Both controls respect this. To return $(e,g)$ take a length at which the matrix block returns $g$ or $-g$. Adding $T$ changes at most the sign, and $T$ is odd, so there is an even length $t_0$ with value $\varepsilon g$, $\varepsilon=\pm1$. Now $2T$ and $2n$ have greatest common divisor 2, so some $t$ satisfies $t\equiv t_0$ modulo $2T$ and, modulo $2n$, $t\equiv2e$ if $\varepsilon=1$ and $t\equiv2e+n$ if $\varepsilon=-1$. The answer is $(e,g)$ or $(e+n/2,-g)$, which is the same element. If $(e,g)$ fixes every slot, then either $e=0$ and $g=1$, or $e=n/2$ and $g=-1$. So the action is faithful. $\square$

Three groups of order 16 are missing among products of rotation groups with one binary factor. Each lies in such a merged group.

| Group | Inside | Generators | Block | $n$ | Slots | Lengths below |
|---|---|---|---|---:|---:|---:|
| Pauli group, $Q_8$ with a central square root of $-1$ | clock of 4 with $Q_8$ | all | $p=11$, $T=165$ | 4 | 96 | 1320 |
| modular, $x^8=y^2=1$, $yxy=x^5$ | clock of 8 with $Q_8$ | $x=(1,i)$, $y=(2,j)$ | $p=11$, $T=165$ | 8 | 192 | 2640 |
| semidihedral, $x^8=y^2=1$, $yxy=x^3$ | clock of 4 with $Q_{16}$ | $x=(1,u)$, $y=(1,f)$ | $p=79$, $T=15405$ | 4 | 640 | 123240 |

For $p=11$ the controls are $X=$ (3 7 / 10 9), $Y=$ (1 9 / 0 1), with $i=$ (3 10 / 10 8) and $j=$ (5 7 / 1 6). For $p=79$ they are $X=$ (30 40 / 78 54), $Y=$ (1 54 / 0 1), with $u=$ (30 78 / 78 58), $f=$ (1 30 / 21 78), where $u^4=f^2=-1$ and $fuf^{-1}=u^{-1}$. The relations follow in one line each. For the semidihedral group $y^2=(2,-1)=1$ and $yxy^{-1}=(1,u^{-1})=(3,-u^{-1})=(3,u^3)=x^3$. For the modular group $y^2=(4,-1)=1$ and $yxy^{-1}=(1,-i)=(5,i)=x^5$.

The Pauli table is small enough to print. The entry for $(e,g)$ is a length that returns $g$ times the $e$-th power of the central root.

| | $e=0$ | $e=1$ | $e=2$ | $e=3$ |
|---|---:|---:|---:|---:|
| $1$ | 0 | 330 | 660 | 990 |
| $i$ | 876 | 1206 | 216 | 546 |
| $j$ | 712 | 1042 | 52 | 382 |
| $k$ | 432 | 762 | 1092 | 102 |

## Every group with at most 26 elements

Abelian groups, products of rotation groups with at most one binary rotation group, and all their subgroups are covered by [the earlier theorem](pass_gap.md). Write $C_n$ for the cyclic group, $D_n$ for the dihedral group of order $2n$ and $\mathrm{Dic}_n$ for its double cover of order $4n$, so $\mathrm{Dic}_2=Q_8$ and $\mathrm{Dic}_4=Q_{16}$. There are 38 nonabelian groups of order at most 26.

| Order | Covered by the earlier theorem | New |
|---|---|---|
| 6, 10, 14, 22, 26 | $D_3,D_5,D_7,D_{11},D_{13}$ | |
| 8 | $D_4,Q_8$ | |
| 12 | $A_4,D_6,\mathrm{Dic}_3$ | |
| 16 | $D_8$, $Q_{16}$, $D_4\times C_2$, $Q_8\times C_2$, two groups of matched pairs in $D_4\times C_4$ | Pauli, modular, semidihedral |
| 18 | $D_9$, $S_3\times C_3$, matched pairs in $S_3\times S_3$ | |
| 20 | $D_{10},\mathrm{Dic}_5$ | $C_5$ with a turn of order four |
| 21 | | $C_7$ with a turn of order three |
| 24 | $S_4$, binary tetrahedral, $D_{12}$, $\mathrm{Dic}_6$, $S_3\times C_4$, $S_3\times C_2^2$, $\mathrm{Dic}_3\times C_2$, $A_4\times C_2$, $D_4\times C_3$, $Q_8\times C_3$, matched pairs in $S_3\times C_8$ and in $S_3\times D_4$ | |

Matched pairs are the pairs whose two parts have the same image in a group of order two. For $D_4\times C_4$ the kernel in $D_4$ is either its rotations or a group of four commuting half turns, which gives the two groups. For $S_3\times D_4$ it is the second kind. The groups of order 20 and 21 are in [groups with cyclic Sylow subgroups](swapped_blocks.md). The counts 1, 2, 1, 3, 1, 9, 3, 3, 1, 1, 12, 1 for orders 6, 8, 10, 12, 14, 16, 18, 20, 21, 22, 24, 26 are the standard ones, so the list is complete.

## Reproduce

`python -B lab/test_two_quaternions.py` checks all 4096 products of the 264-slot table against integer quaternion multiplication, all 256 products of the Pauli table, and the relations and all sixteen answers of the modular and semidihedral groups, using only the permutations. `python -B lab/two_quaternions.py` prints the 64 lengths. [The programs](../../lab/two_quaternions.py) use the standard library.

[TwoQuaternions.lean](../../proofs/TwoQuaternions.lean) follows `ThreePass.lean`. Its theorem `one_pass` states that one finite group with two fixed elements has a length for every element of $Q_8\times Q_8$, that different elements get different answers, and that answers multiply as the elements do. The group consists of pairs of invertible matrices modulo 23 and 53. The passage from matrices to 264 slots is the paragraph on slots above and is not part of the Lean file. The merged tables are not in Lean either.

## Limits

* The largest length used for $Q_8\times Q_8$ is 12,457,758, which means about fifty million moves. This is an existence result and not a practical device.
* We do not claim that the numbers of slots or the lengths are least.
* All groups with explicit tables here or in [the earlier note](pass_gap.md) have abelian Sylow 3-subgroups, and so have all products, subgroups and sign quotients made from them. So an explicit table for one of the two nonabelian groups of order 27 needs a new kind of block. [A table exists](every_group.md) for them too.

## Prior work

The matrices extend [the single binary factor](pass_gap.md). We did not find a theorem on tables in one pass in a targeted search.

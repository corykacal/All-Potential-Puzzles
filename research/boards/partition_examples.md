# When one entrance should use several copies

A target relation specifies which ordered entrance–exit pairs must work. Split its ones among copies of a middle station. One copy may serve nested sets of exits. Its **height** is the number of distinct nonempty exit sets among its entrances. The allowed maximum is R. Each required pair must occur exactly once. A copy can omit some entrances or exits.

Here is a nine-pair design in which allowing one more level twice reduces the required copies from **four to three to two**. At height three, keeping each entrance together costs three copies. Keeping each exit together also costs three.

| Entrance | Exit 1 | Exit 2 | Exit 3 | Exit 4 |
|---|---:|---:|---:|---:|
| A | 1 | 0 | 1 | 1 |
| B | 1 | 1 | 0 | 1 |
| C | 0 | 1 | 1 | 0 |
| D | 1 | 0 | 0 | 0 |

This note studies the partition problem conditional on the allowed height. A **Ferrers part** is a binary matrix whose nonempty row neighborhoods form a chain under inclusion. Its transpose has the same height. Indeed the successive nonempty differences along a chain give exactly the distinct nonempty column neighborhoods in reverse order. The [triangular station construction](spine_tradeoff.md) prices individual nested relations. An arbitrary target table such as this one may require an external specification of compatible pairs. A single sum of entrance and exit prices under one threshold always gives a nested table. Under the [price tolerance contract](../travel/price_tolerance.md#physical-contract), the admissible heights satisfy $(3R-1)\rho<1$ for relative price error $\rho$. That result turns the partitions below into integer prices. The labels here use letters for entrances and numbers for exits, with the same matrix orientation as the companion note.

## A small design with two changes of optimum

Write a matrix as rows separated by slashes. A sum here is an ordinary integer sum. A 2 in the result would be an error.

| R | Exact copies | A partition of 1011/1101/0110/1000 |
|---:|---:|---|
| 1 | 4 | One rectangle per entrance |
| 2 | 3 | 1000/1101/0000/1000 + 0010/0000/0110/0000 + 0001/0000/0000/0000 |
| 3 | 2 | 1001/1101/0000/1000 + 0010/0000/0110/0000 |

The first three entrances have pairwise incomparable neighborhoods, as do the first three exits. Either one-sided grouping therefore needs at least three parts regardless of R. Joining entrance D to A or exit 4 to exit 1 attains three for $R\ge2$. Thus two copies require splitting on **both** sides.

The determinant is −2. Rank alone forces four rectangles at $R=1$. At $R=2$ a stronger obstruction rules out two parts. At $R=3$ even unrestricted height cannot merge the incomparable rows into one part.

### A determinant bound for two stations

If a relation is the disjoint sum of two Ferrers parts of heights $h_1,h_2$, **every square minor of order k** has absolute determinant at most

$$
\binom{h_1+h_2}{k}.
$$

Use zero for a binomial coefficient with lower index greater than the upper index.

**Proof.** Factor the relation as $AB$. Each of the $h_1+h_2$ intermediate coordinates represents one nonempty neighborhood class in one part. A records membership of entrances in these classes. B has one row per class, its indicator of allowed exits. The product counts routes and equals the target table by disjointness.

Every square minor of A has determinant 0 or ±1. In each row at most one 1 comes from each of the two groups of columns. Expand along any row with at most one 1 and induct. If all rows have two, the two column-group sums are equal, giving determinant zero. For a square minor of B, sort the selected rows within each group by inclusion. Subtract the preceding selected row within the group, working from largest to smallest. The determinant is unchanged up to sign. Each column now has at most one 1 per group. Apply the previous argument to the transpose. The Cauchy–Binet expansion of a minor of $AB$ has at most the stated number of terms, each of absolute value at most one. ∎

In the nine-pair design, a total height of four would bound the determinant by one. Hence two copies require total height at least **five**, attained by the displayed heights three and two. This test also works if the two stations have different height limits.

## The first gaps against one-sided grouping

Write $d_R=P_R(M)$ for the optimum. Whole-row grouping partitions the nonempty rows into chains with at most R distinct neighborhoods each. Whole-column grouping is the transposed problem. A strict gap means $d_R$ beats **both**. Duplicate rows may be grouped together without increasing height.

* **For every $R\ge2$** a smallest gap is the six-cycle 011/101/110. Three incomparable rows and columns force three in either grouping. Two parts suffice, 010/000/110 and 001/101/000. One fails. With at most two rows or columns, a strict improvement would require a single part, which is already a whole grouping. On three by three boards, pairwise incomparability of all three rows forces all singletons or all doubletons. Mixing a singleton with a doubleton would require the doubleton to be its complement, leaving no third incomparable subset. The singleton case is a permutation matrix and requires three parts. This gives exactly the six labeled examples at this size.
* **For $R=1$** a smallest gap is 0101/1110/0110/1000. Both one-sided counts are four. Three rectangles suffice, 0101/0000/0000/0000, 0000/1000/0000/1000 and 0000/0110/0110/0000. Two disjoint rectangles must use disjoint rows or disjoint columns, so two could never beat both one-sided counts. A strict gap at height one needs at least four rows and four columns.

## Even switching sides after each choice can fail

A stronger algorithm can remove a part consisting of complete remaining rows, then a part of complete remaining columns, and so on in either order. At height one the smallest failure requires at least five rows and five columns. It occurs on

$$
M=\begin{pmatrix}
0&1&1&0&0\\
0&1&1&1&1\\
1&1&0&1&1\\
1&1&1&1&0\\
0&0&1&1&0
\end{pmatrix}.
$$

**Four rectangles suffice.** Use rows 1–2 with columns 2–3, rows 2–3 with columns 4–5, rows 3–4 with columns 1–2 and rows 4–5 with columns 3–4. The leading four-by-four minor is −1. Thus four are necessary.

**Removing a whole side first costs five.** All rows and all columns are distinct. The first rectangle under this rule can remove only one row or one column. The vector $v=(1,-1,1,-1,1)^T$ satisfies $Mv=M^Tv=0$. Because every coefficient is nonzero, deletion of any single row or column leaves rank four. Four further rectangles are necessary. Five single rows work.

**Minimal dimensions.** In a partition by at most three rectangles, draw one vertex per rectangle and join two when they share a row. An isolated vertex gives a rectangle consisting of whole rows. If there is no isolated vertex, some vertex meets every other vertex. That rectangle cannot share a column with any of its neighbors, by disjointness of cells. It therefore consists of whole columns. Remove the chosen rectangle and repeat. If either side has at most four indices, either three or fewer rectangles suffice and this argument applies, or four single rows or columns already attain the optimum.

**A second exact tolerance profile.** This same table has $d_2=3$ and $d_3=2$. The following witnesses sum to M in each line.

| R | Parts |
|---|---|
| 2 | 01100/01100/00000/01100/00100 + 00000/00010/10010/10010/00010 + 00000/00001/01001/00000/00000 |
| 3 | 01100/01100/00000/11110/00100 + 00000/00011/11011/00000/00010 |

If two height-two parts sufficed, their row spaces would each have dimension at most two. Their sum contains the dimension-four row space of M and therefore equals it. Every row of each part is consequently orthogonal to v. Such a nonzero binary row has even size. The two-element rows 1 and 5 of M cannot split and must be in different parts since they are incomparable. Each contains column 3. Every nonempty row in either part must contain column 3 as well, since it is comparable to one of these rows and cannot be smaller than two. Row 3 of M excludes column 3, a contradiction. A single part fails at every height by the same incomparable pair.

### Reproduce the five-by-five example

Run the [compiler](../../lab/tolerance.py) at each height from the project root. These checks returned four, three and two copies respectively. Equivalent partitions may differ from those printed above.

```powershell
foreach ($height in 1, 2, 3) {
    $board = py -3 -B lab/tolerance.py 01100 01111 11011 11110 00110 --height $height --gap 1 | ConvertFrom-Json
    Write-Output "R=$height copies=$($board.copies.Count)"
}
```

## Exhaustive small classification

Use labeled binary tables with no empty rows or columns. Count a class up to independent row and column permutations, keeping the entrance and exit roles distinct. Each cell below gives **labeled tables / classes**. Each gap column counts strict improvement over the better whole-side grouping.

| Size | All | Gap at R=1 | Gap at R=2 | Gap at R=3 |
|---|---:|---:|---:|---:|
| 3 × 3 | 265 / 17 | 0 / 0 | 6 / 1 | 6 / 1 |
| 3 × 4 | 2,161 / 42 | 0 / 0 | 132 / 3 | 132 / 3 |
| 4 × 4 | 41,503 / 179 | 1,728 / 4 | 4,344 / 20 | 5,976 / 26 |

At four by four, exactly **2,808 tables in nine classes** have $(d_1,d_2,d_3)=(4,3,2)$. Of these, 2,232 tables in eight classes also beat both whole-side groupings at height three. The nine-pair design above has the fewest ones among those eight classes. No four-by-four table beats both whole-side groupings at all three heights. At five by five, 10101/01010/11111/11001/00111 gives $(4,3,3)$ against $(5,4,4)$ for either one-sided grouping. The last statement is one checked instance.

### Reproduction by two searches

1. Enumerate all $2^{mn}$ binary tables. For every remaining set of cells S use $D_R(\varnothing)=0$. Pick the first 1 and enumerate all subsets P of S containing it. Retain P exactly when its distinct nonzero row masks, sorted numerically, form an inclusion chain of length at most R. Then $D_R(S)=1+\min_P D_R(S\setminus P)$. Every solution has a unique part containing the chosen cell. Memoize by bit mask. For whole sides restrict P to unions of full rows throughout, then repeat on the transpose.
2. Independently enumerate multisets of m nonzero n-bit rows whose union contains all n columns. Retain the lexicographically first sorted row tuple under all column permutations. Compute the optimum by choosing a submask of each row, requiring the first occupied cell and testing nesting, then sorting the residual rows before recursion. Recover the labeled multiplicity of each class by multiplying the number of distinct sorted tuples under column permutations by $m!/\prod_j t_j!$, where $t_j$ are the row multiplicities.

The two counts agreed. Both searches also checked the displayed individual five-by-five tables. The largest tables in the census have only sixteen cells. For the selected larger instances the first search indexed only the sixteen allowed cells. No estimate of larger populations is implied.

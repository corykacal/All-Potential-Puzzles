# Twelve stages are needed to force two starts into order

**Every order with at most eleven stages that can be drawn in the plane without disturbing its intervals can be drawn so that its starting stages stay unordered. Twelve stages are the smallest number where this can fail.**

Status: the lower bound is `computed` (all orders with at most eleven stages up to isomorphism). The upper bound is the `written` proof in [Twelve stages can force comparable starts](pointed_gap.md). [ComparableStarts.lean](../../proofs/ComparableStarts.lean) proves that a smallest exception has no block of stages that all others treat alike, except single stages and the whole order (`smallest_has_no_blocks`), and that adding an unrelated stage keeps an exception (`exception_pad`). These are `Lean-accepted`. The twelve-stage example is not in Lean yet.

## Exact definitions used by the count

An order is a finite strict partial order $P$. Write $x<y$ for its comparisons.

* A **plane** for $P$ is a pair of lists, each containing every stage once. The plane puts $x$ below $y$ when $x$ comes before $y$ in both lists. Every comparison of $P$ must hold in the plane. In addition no old interval may receive an outsider: if $x<z$ in $P$ and the plane puts $x$ below $y$ and $y$ below $z$, then $x<y$ and $y<z$ in $P$.
* A plane **separates the minima** when no two minimal stages of $P$ are comparable in the plane. This is the same as saying that every minimal stage of $P$ remains minimal in the plane. Indeed if some stage $y$ comes below a minimal stage $m$, then a minimal stage of $P$ at or below $y$ comes below $m$ as well.
* An **exception** is an order that has a plane, while none of its planes separates the minima.

## Counts

Orders are counted up to isomorphism.

| Stages | Orders | Have a plane | Have a plane separating the minima | Exceptions |
|---:|---:|---:|---:|---:|
| 6 | 318 | 316 | 316 | 0 |
| 7 | 2,045 | 1,988 | 1,988 | 0 |
| 8 | 16,999 | 15,573 | 15,573 | 0 |
| 9 | 183,231 | 147,626 | 147,626 | 0 |
| 10 | 2,567,284 | 1,639,533 | 1,639,533 | 0 |
| 11 | 46,749,427 | 20,715,524 | 20,715,524 | 0 |

All orders with at most five stages have a plane separating the minima.

The numbers of orders agree with the published table of Brinkmann and McKay.

A second program with another generator and another search gives the same two right-hand columns for every size through eleven and no exception. Among the orders without a plane, those where every proper part has a plane number 2, 3, 61, 16, 89 and 553 on 6, 7, 8, 9, 10 and 11 stages (`computed` by the second program).

## Reproduce

[comparable_starts.cpp](../../lab/comparable_starts.cpp) and [comparable_starts_second.cpp](../../lab/comparable_starts_second.cpp) are the two programs. Each header says how to compile and call it. The first takes about a minute and a half for eleven stages with its pruning.

## Scope and limits

The census of orders with twelve stages was not finished. Two of its parts were run and contain the known kind of exception. No earlier result was found in the library.

# Second reading of the size of a device for departure

**Status: draft of a review.** Every step of [departure_dimension.md](departure_dimension.md) was rederived by hand from the definitions and holds, after three small repairs:

1. Proposition 5 and Lemma 2: the disc must be taken in the coordinates $\tan\frac{s-s_0}2,\tan\frac{t-t_0}2$, so that the family of zero sets is semialgebraic, as Hardt's theorem requires.
2. Proposition 8: the open cubes $(-1,1)^n$, not only the closed ones, must cover $N$. Otherwise the partition of unity need not exist.
3. Theorem 3 needs the review's semialgebraic structure of $N$ and its cover (7.3 of [departure_criterion_section2_review.md](departure_criterion_section2_review.md)).

The bound of Theorem 3 can also be lowered. In part (ii) of Proposition 8 use arcs only across faces of dimension $n-1$. The set $A$ is then an orientable $n$-dimensional handlebody with handles of index 0 and 1. It embeds in $\mathbb R^n$, so $k\ge2n$ suffices in place of $4n+1$, and $D(d)=(3^d-1)/2$ suffices in place of $(9\cdot5^{d-2}-1)/2$. The proof of this smaller bound and the verdict for each step are not written out here, so the smaller bound is unchecked and this review is incomplete. Two check programs are in partial/departure_dimension/.

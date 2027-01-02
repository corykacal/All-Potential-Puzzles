# Smooth sliding has exactly the loops of whole steps

**For a puzzle player.** Parts made of unit cubes slide in a box without turning. Smooth play gives
no new place to go, and also no new way around: two plays can be changed smoothly into each other
exactly when they differ by swapping slides that do not disturb each other. For hooked parts a
"slide" must mean a group of parts that slides together. For rectangular blocks single slides are
enough.

Status: this page is a proof on paper. What Lean has accepted is listed in the header of
`SmoothLoops.lean`.

## Setting

Finitely many parts `P` and axes `1..d`. Part `p` is a set `C_p` of whole cells (perhaps infinite, like
the outside of a box). An arrangement `a` gives every part a place `a_p` in `R^d`; the parts outside a
set `M` never move and sit at whole places. Cell `c` of `p` then fills `a_p + c + [0,1]^d`. Two unit
cubes overlap exactly when their places differ by less than 1 along *every* axis. So `a` is **legal**
when for all cells `c` of `p` and `d` of `q`, `p != q`, some axis `x` has

    a_{p,x} + (c_x + 1 - d_x) <= a_{q,x}    or    a_{q,x} + (d_x + 1 - c_x) <= a_{p,x}.      (*)

Call an inequality `a_{p,x} + k <= a_{q,x}` with a whole `k` a **bond**. A bond lives on one axis. `X` is the
space of legal arrangements. A **whole step** moves a group `S` of parts of `M` by one cell along one axis,
between two legal whole arrangements.

## 1. Rounding

For `0 <= t < 1` let `r_t(s)` be `s` rounded up if its fractional part is above `t`, and down otherwise.
So `r_t(s) = ceil(s - t)`: it is monotone, commutes with whole shifts and fixes whole numbers.
The floor is the case of a `t` above all fractional parts that occur, the ceiling is `t = 0`.

**Lemma 1.** Choose a level `t_x` for every axis, and round all places along `x` with `r_{t_x}`. Every bond that
holds before holds after. So a legal arrangement stays legal, and parts at whole places stay.

*Proof.* `a_p + k <= a_q` gives `r_t(a_p) + k = r_t(a_p + k) <= r_t(a_q)`. A bond uses one axis, so the
levels of different axes do not have to agree. Both sides of a bond use the same level; this is why one
may not round parts up and down at will. (Two cells at 0.5 and 1.5 on a line are legal. Rounding the first up
and the second down puts both at 1.) ∎

## 2. Legal arrangements fill whole prisms

For an arrangement `a` and an axis `x` the vectors `r_t(a_{.,x})`, `0 <= t < 1`, form a chain
`v < v + 1_{S_1} < ... < v + 1_{S_k}` with `S_1 ⊂ ... ⊂ S_k ⊂ M` strictly growing and `v` the floor. They are the corners of a
simplex `D_x(a)`. The **prism** of `a` is `D(a) = D_1(a) x ... x D_d(a)`. Its corners are the roundings of
Lemma 1. Since `s` is the average of `r_t(s)` over `t`, the point `a` is a mixture of the corners in which all of them
have positive weight, so `a` is in the inside of `D(a)`. The simplices belong to the standard
triangulation of space by the planes `a_p = k` and `a_p - a_q = k`, so the prisms form a polyhedral
complex: every `a` is in the inside of exactly one prism, and prisms meet in common faces.

**Theorem 2.** `a` is legal ⇔ all corners of `D(a)` are legal ⇔ all points of `D(a)` are legal.
Hence `X` *is* the union of all prisms whose corners are legal whole arrangements. Nothing has to
be deformed.

*Proof.* Let `m = floor(a_{q,x} - a_{p,x})`. From `a_p + m <= a_q <= a_p + m + 1` and Lemma 1 the difference of `q` and `p`
along `x` is `m` or `m + 1` at every corner, so it lies in `[m, m+1]` on all of `D(a)`. A bond that holds at `a`
has `k <= m`, so it holds on `D(a)`. This gives "legal ⇒ all points legal ⇒ all corners legal". Now let all
corners be legal and take cells `c` of `p`, `d` of `q`. Let `u_x = a_{q,x} + d_x - a_{p,x} - c_x`. Some axis has `u_x != 0` at every
corner of `D_x(a)`. Otherwise choose for each axis a corner with `u_x = 0`; together they are one corner of the product
`D(a)`, and there the two cells coincide. On this axis the corner values of `u_x` are whole, not 0 and within one unit
`[m', m'+1]`, so all are `>= 1` or all are `<= -1`. This is one bond of (*) that holds at all corners, hence at all their
mixtures, hence at `a`. ∎

## 3. Loops

The edges of the complex are the whole steps of groups. Its two-dimensional pieces are
**triangles** (`v`, `v + S`, `v + T` along one axis, `S ⊂ T`) and **squares** (`S` along `x`, `T` along `y`, `x != y`).

**Theorem 3.** (a) Every smooth play between whole arrangements can be deformed, with fixed ends and
through legal plays, into a walk of whole steps. (b) Two walks with the same ends can be deformed into each
other exactly when one becomes the other by these exchanges: *there and back* (a step and its reverse
may be added or removed); *together or in turn* (the slide of `T` is the slide of `S` and then that of `T \ S`
in the same direction, if the arrangement in between is legal); *swap* (slides along two different axes may
change their order if all four arrangements are legal).

*Proof.* By Theorem 2, `X` is a polyhedral complex with these corners, edges and two-dimensional pieces. In every
such complex paths between corners deform into edge paths, and edge paths are deformable
into each other exactly through the boundaries of two-dimensional pieces (edge-path groupoid). ∎

Two disjoint groups `S`, `T` that slide along the *same* axis are covered: `v, v+S, v+T, v+S+T` is two
triangles. If `v`, `v+S`, `v+T` are legal then so is `v+S+T`, because each pair of parts has the relative place
it has in one of the other three.

## 4. Single slides: true for blocks, false for hooked parts

**The cube version fails in general.** Ring of 7 cells (3x3 without the centre and one corner) around a
single cell in the plane: neither part can move alone, both together can. Around this start the complex of single slides is
a set of separate points, while this piece of `X` is a plane. So groups are needed. A search through all pairs of connected parts
in the plane found no such pair with fewer than 8 cells in total.

**Theorem 4.** Let every part of `M` be a rectangular block; the fixed parts may have any shape. Then
`X` shrinks (strong deformation retraction) onto the cube complex `Q` of all unit cubes with legal corners: edges are
single slides of one block, squares are two independent single slides. So two walks of single
slides can be deformed into each other exactly through swaps of independent slides and there and back.

*Proof.* This is the push of Alpert, Bauer, Kahle, MacPherson and Spendlove. By Theorem 2 a cube
with legal corners lies in `X`, since it is a union of prisms. Blocks `p`, `q` are apart exactly when along some axis
`a_p + w_p <= a_q` or `a_q + w_q <= a_p`, with widths `w >= 1`. Let `s` be a cube `v + [0,1]^E` with centre `b`, not in `Q`, whose
inside meets `X`. In the inside of `s` a condition between a block and a fixed cell is constant. One between two
blocks is constant or says `y_q >= y_p` for the offsets from `b`, and then `v_q = v_p + w_p > v_p`. So the inside of `s` in `X` is given
by clauses "one of these `y_q >= y_p`", at least one of them not always true. Let `e` have
the entries `ε v_{p,x}`. It satisfies all these inequalities strictly, so `o = b - e` is not in `X`. Push every
other point of `s` straight away from `o` to the boundary of `s`. Offsets change from `y` to `(1+λ) y + λ e`, so every
`y_q >= y_p` stays true and the point stays in `X`. Points on the boundary rest. Do this for all such cubes of the highest
dimension, then for the next lower one, and so on. What remains is `Q`. ∎

## What was known

* H. Alpert, U. Bauer, M. Kahle, R. MacPherson, K. Spendlove, *Homology of configuration spaces of hard squares
  in a rectangle*, Algebr. Geom. Topol. 23 (2023), Theorem 3.5, https://arxiv.org/abs/2010.14480: Theorem 4 for equal
  squares in a rectangle.
* Rounding at a level of the fractional part is the digitization of clock readings: T. Henzinger, Z. Manna,
  A. Pnueli, *What good are digital clocks?*, ICALP 1992 (read only through J. Ouaknine, J. Worrell, *Revisiting
  digitization, robustness, and decidability for timed automata*, LICS 2003, which credits it).
* Triangulating space by `a_p = k`, `a_p - a_q = k` is standard (affine Coxeter arrangement of type A).
  The edge-path description of loops in a complex is textbook material (Spanier, *Algebraic Topology*, chapter 3).
* Complexes of independent moves of robots made of modules: A. Abrams and R. Ghrist, *State complexes for metamorphic
  robots*, https://arxiv.org/abs/cs/0307004. There the moves are discrete from the start.
* A targeted search found no source for solids made of several cubes with fixed walls.

Not covered: turning, tilting inside the play of printed parts, distances and times.

/-!
# With pushes of one cell, one loose key is not enough

This theorem is about pushes of ONE cell. Every plate has two places, and they are one cell apart.
For longer pushes the answer is different. There one loose bar and a fixed card play every list of
moves of single sliders, as long as the bar stays level. That is a written result without a Lean
proof. It is the entry `punched_card` in index/theorems.md.

A box holds plates that the player slides. One more part, the key, lies loose inside. All parts are
solids made of unit cubes. The only rule is that two parts never share a cell and no part leaves the
room of the box. Each plate slides along an axis of its own. The plates show a position of a puzzle
that has one piece with two places for every plate.

Two loose parts are always enough. `universal_box` in UniversalBox.lean gives one box with plates, a
comb and a key that makes every puzzle with two-place pieces. Its pushes are one cell long too. This
file shows that one loose part is not enough for such pushes. Take seven pieces and allow a position
exactly when one or two of them are pushed in. No box with seven plates and one key is this puzzle,
whatever shapes the parts have. So two is the exact number for plates that slide by one cell.

The box is the same puzzle when two things hold. The plates can show exactly the allowed positions.
For every number k, a play with exactly k plate moves joins two arrangements exactly when the puzzle
has a solution with k moves. Moves of the key alone are free and are not counted.

## What is proved

* `one_key`: the theorem above, for seven or more plates. Each push is one cell long and may go
  either way along its axis. Every part may have any shape and may even fall into several pieces.
  The theorem also covers steps in which a group of parts slides together, such as the key and some
  plates. A step that moves m plates counts as m moves. A key without cells is allowed too, so a box
  without loose parts is covered.
* `one_key_two_axes`: when the plates use only two of the three axes, five plates are enough for the
  same conclusion. Here parts move one at a time.
* `five_regions`: in the plane grid there are no five connected regions that are joined two by two by
  ten connected regions which avoid all others. This lemma stands on its own and uses no boxes.
* `no_drawing`: the same for five points and ten walks.
* `one_or_two_iff`: the puzzle is the one that its name says.

## Why it is true

1. Every two plates show all four joint positions in the puzzle. So the plates never touch each
   other or the box, and only the key decides which positions are legal (`quiet`).
2. The key never leaves two plates free at once. Otherwise both could be pulled out and both could
   be pushed in, and one of the two results has no piece in or three pieces in (`two_free`).
3. Let the key slide one cell along the axis of a plate that stands still. A plate and the key keep
   their contact when both move together. So the plate is free in both places before the step or
   after it (`free_twice`). With three plates on this axis two of them are free at once. So the key
   never slides along an axis with three plates (`no_slide`). If a plate carries the key along,
   another plate with the same direction leads to the same contradiction (`no_carry`). This is where
   the length of a push matters. A step of the key by one cell changes the contact as much as a whole
   push of the plate. With longer pushes it does not.
4. Seven plates on three axes put three plates on one axis. So the key stays in one plane while one
   piece or none moves (`level_together`).
5. Take five plates. The places of the key with one of them in are five connected regions of the
   plane. The places with two of them in join these regions two by two. Regions for positions without
   a common piece never meet (`apart_pairs`). Such a drawing does not exist (`five_plates`).

## What was known

Steps 4 and 5 end in the classical fact that five points cannot all be joined in the plane without a
crossing. The proof here counts crossings with rays modulo two, in the spirit of van Kampen, Hanani
(1934) and Tutte (1970). A. Skopenkov, Invariants of graph drawings in the plane (2018,
https://arxiv.org/abs/1805.10237), Section 1.4, gives a short proof of this kind for polygonal
lines. No version for walks in a grid was found. P. Nguyen and S. Cook, The complexity of proving
the discrete Jordan curve theorem (2010, https://arxiv.org/abs/1002.2954), use a related count of
crossings in grid columns.

Graphs that describe which connected sets of the plane meet are called string graphs. F. W. Sinden,
Topology of thin film RC-circuits (1966, https://doi.org/10.1002/j.1538-7305.1966.tb01713.x), and
G. Ehrlich, S. Even and R. E. Tarjan, Intersection graphs of curves in the plane (1976,
https://doi.org/10.1016/0095-8956(76)90022-8), show that not every graph is one. Put a new point on
every edge of a graph. The result is a string graph exactly when the graph can be drawn without
crossings. This was read in a summary and not in the papers. `five_regions` is the case of five
points with all ten edges.

No earlier theorem was found on how many loose parts a puzzle needs. In this library
`one_hidden_bar` in PairGates.lean is the neighbour in one dimension. One hidden straight bar never
enforces that at least one of three or more two-place switches is on.

## What is not covered

Pushes of more than one cell are not covered, and the answer changes there, as said at the top.

Turning parts and gaps between the parts are not covered. Continuous sliding is not treated here.
`glide_iff_whole` in GridMotion.lean turns it into whole steps of groups of parts, and `one_key`
allows such steps. The proof uses only plays in which one piece or none moves.

The smallest number of pieces for which one key fails is open. With plates on all three axes the
proof here needs seven of them.
-/

namespace OneKey

/-! ## Walks in the plane grid -/

/-- A point of the plane grid. -/
abbrev Pt := Int × Int

/-- `q` is one unit step away from `p`. -/
def Near (p q : Pt) : Prop :=
  (q.1 = p.1 ∧ (q.2 = p.2 + 1 ∨ q.2 = p.2 - 1)) ∨ (q.2 = p.2 ∧ (q.1 = p.1 + 1 ∨ q.1 = p.1 - 1))

/-- `q` can be reached from `p` by unit steps that stay in `A`. -/
inductive Reach (A : Pt → Prop) (p : Pt) : Pt → Prop
  | stop : A p → Reach A p p
  | step {q r : Pt} : Reach A p q → Near q r → A r → Reach A p r

theorem Reach.mono {A B : Pt → Prop} {p q : Pt} (h : ∀ t, A t → B t) (r : Reach A p q) :
    Reach B p q := by
  induction r with
  | stop a => exact .stop (h _ a)
  | step _ n a ih => exact .step ih n (h _ a)

theorem Reach.trans {A : Pt → Prop} {p q r : Pt} (f : Reach A p q) (g : Reach A q r) :
    Reach A p r := by
  induction g with
  | stop _ => exact f
  | step _ n a ih => exact .step ih n a

/-- This is 1 if the step from `p` to `q` crosses the ray that starts just above `t` and runs to
the right. Otherwise it is 0. -/
def cross (p q t : Pt) : Int :=
  if t.1 < p.1 ∧ ((p.2 = t.2 ∧ q.2 = t.2 + 1) ∨ (q.2 = t.2 ∧ p.2 = t.2 + 1)) then 1 else 0

/-- This is 1 if `p` lies in a lower row than `q`, or in the same row to the right of `q`.
Otherwise it is 0. -/
def before (p q : Pt) : Int :=
  if p.2 < q.2 ∨ (p.2 = q.2 ∧ q.1 < p.1) then 1 else 0

theorem before_swap {p q : Pt} (h : p ≠ q) : before p q + before q p = 1 := by
  have h' : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun e => h (Prod.ext e.1 e.2)
  unfold before
  split <;> split <;> omega

theorem cross_flat {p q : Pt} (e : q.2 = p.2) (t : Pt) : cross p q t = 0 := by
  unfold cross
  exact if_neg (by omega)

theorem cross_up {p q : Pt} (e : q.2 = p.2 + 1) (t : Pt) :
    cross p q t = if t.1 < p.1 ∧ t.2 = p.2 then 1 else 0 := by
  unfold cross
  split <;> split <;> omega

theorem cross_swap {p q : Pt} (e : Near p q) (t : Pt) : cross q p t = cross p q t := by
  unfold Near at e
  unfold cross
  split <;> split <;> omega

/-- One step up and one point that is not an end of it. -/
theorem up_point {p q t : Pt} (e1 : q.1 = p.1) (e2 : q.2 = p.2 + 1) (hq : q ≠ t) :
    (cross p q t + before p t + before q t) % 2 = if p.1 < t.1 ∧ t.2 = p.2 + 1 then 1 else 0 := by
  have hq' : ¬ (q.1 = t.1 ∧ q.2 = t.2) := fun e => hq (Prod.ext e.1 e.2)
  rw [cross_up e2]
  unfold before
  split <;> split <;> split <;> split <;> omega

/-- One step to the right and one point that is not an end of it. -/
theorem flat_point {p q t : Pt} (e1 : q.1 = p.1 + 1) (e2 : q.2 = p.2) (hp : p ≠ t) (hq : q ≠ t) :
    (cross p q t + before p t + before q t) % 2 = 0 := by
  have hp' : ¬ (p.1 = t.1 ∧ p.2 = t.2) := fun e => hp (Prod.ext e.1 e.2)
  have hq' : ¬ (q.1 = t.1 ∧ q.2 = t.2) := fun e => hq (Prod.ext e.1 e.2)
  rw [cross_flat e2]
  unfold before
  split <;> split <;> omega

/-- A step up or a step to the right. -/
def Forward (p q : Pt) : Prop := (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 + 1 ∧ q.2 = p.2)

theorem Near.forward {p q : Pt} (e : Near p q) : Forward p q ∨ Forward q p := by
  unfold Near at e
  unfold Forward
  omega

theorem forward_step {p q r s : Pt} (e : Forward p q) (f : Forward r s) (h1 : p ≠ r) (h2 : p ≠ s)
    (h3 : q ≠ r) (h4 : q ≠ s) :
    (cross p q r + cross p q s + cross r s p + cross r s q +
      before p r + before p s + before q r + before q s) % 2 = 0 := by
  have h3' : ¬ (q.1 = r.1 ∧ q.2 = r.2) := fun e => h3 (Prod.ext e.1 e.2)
  rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have a := up_point e1 e2 h3
    have b := up_point e1 e2 h4
    rcases f with ⟨_, f2⟩ | ⟨_, f2⟩
    · rw [cross_up f2 p, cross_up f2 q]
      split at a <;> split at b <;> split <;> split <;> omega
    · rw [cross_flat f2 p, cross_flat f2 q]
      split at a <;> split at b <;> omega
  · have a := flat_point e1 e2 h1 h3
    have b := flat_point e1 e2 h2 h4
    rcases f with ⟨_, f2⟩ | ⟨_, f2⟩
    · rw [cross_up f2 p, cross_up f2 q]
      split <;> split <;> omega
    · rw [cross_flat f2 p, cross_flat f2 q]
      omega

/-- Two unit steps without a common end. The crossings of the four rays and the order of the four
ends add up to an even number. -/
theorem step_step {p q r s : Pt} (e : Near p q) (f : Near r s) (h1 : p ≠ r) (h2 : p ≠ s)
    (h3 : q ≠ r) (h4 : q ≠ s) :
    (cross p q r + cross p q s + cross r s p + cross r s q +
      before p r + before p s + before q r + before q s) % 2 = 0 := by
  rcases e.forward with e' | e' <;> rcases f.forward with f' | f'
  · exact forward_step e' f' h1 h2 h3 h4
  · have := forward_step e' f' h2 h1 h4 h3
    rw [cross_swap f p, cross_swap f q] at this
    omega
  · have := forward_step e' f' h3 h4 h1 h2
    rw [cross_swap e r, cross_swap e s] at this
    omega
  · have := forward_step e' f' h4 h3 h2 h1
    rw [cross_swap f p, cross_swap f q, cross_swap e r, cross_swap e s] at this
    omega

/-- A walk from `p` to `q` inside `A`. The number `w t` counts how often it crosses the ray
of `t`. -/
inductive Walk (A : Pt → Prop) (p : Pt) : Pt → (Pt → Int) → Prop
  | stop : A p → Walk A p p (fun _ => 0)
  | step {q r : Pt} {w : Pt → Int} : Walk A p q w → Near q r → A r →
      Walk A p r (fun t => w t + cross q r t)

theorem Reach.walk {A : Pt → Prop} {p q : Pt} (r : Reach A p q) : ∃ w, Walk A p q w := by
  induction r with
  | stop a => exact ⟨_, .stop a⟩
  | step _ n a ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨_, .step hw n a⟩

theorem Walk.first {A : Pt → Prop} {p q : Pt} {w : Pt → Int} (f : Walk A p q w) : A p := by
  induction f with
  | stop a => exact a
  | step _ _ _ ih => exact ih

theorem Walk.last {A : Pt → Prop} {p q : Pt} {w : Pt → Int} (f : Walk A p q w) : A q := by
  cases f with
  | stop a => exact a
  | step _ _ a => exact a

theorem step_walk {A B : Pt → Prop} (apart : ∀ t, A t → ¬ B t) {p q r s : Pt} {w : Pt → Int}
    (e : Near p q) (hp : A p) (hq : A q) (f : Walk B r s w) :
    (cross p q r + cross p q s + w p + w q +
      before p r + before p s + before q r + before q s) % 2 = 0 := by
  induction f with
  | stop _ => dsimp only; omega
  | @step s u w f n hu ih =>
    have ne : ∀ {a b}, A a → B b → a ≠ b := fun ha hb e => apart _ ha (e ▸ hb)
    have := step_step e n (ne hp f.last) (ne hp hu) (ne hq f.last) (ne hq hu)
    dsimp only
    omega

/-- **Two walks without a common point.** The crossings of the rays of the four ends and the order
of the four ends add up to an even number. -/
theorem walk_walk {A B : Pt → Prop} (apart : ∀ t, A t → ¬ B t) {p q r s : Pt} {w u : Pt → Int}
    (e : Walk A p q w) (f : Walk B r s u) :
    (w r + w s + u p + u q + before p r + before p s + before q r + before q s) % 2 = 0 := by
  induction e with
  | stop _ => dsimp only; omega
  | @step q v w e n hv ih =>
    have := step_walk apart n e.last hv f
    dsimp only
    omega

/-! ## Five points cannot all be joined in the plane -/

/-- **Five points in the plane grid.** It is impossible to join every two of them by a walk so that
walks without a common end never meet. -/
theorem no_drawing (v : Fin 5 → Pt) (A : Fin 5 → Fin 5 → Pt → Prop)
    (walk : ∀ i j, i < j → Reach (A i j) (v i) (v j))
    (apart : ∀ i j k l, i < j → k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      ∀ t, A i j t → ¬ A k l t) : False := by
  have ex : ∀ e : Fin 5 × Fin 5, ∃ w : Pt → Int,
      e.1 < e.2 → Walk (A e.1 e.2) (v e.1) (v e.2) w := by
    intro e
    by_cases h : e.1 < e.2
    · obtain ⟨w, hw⟩ := (walk _ _ h).walk
      exact ⟨w, fun _ => hw⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  obtain ⟨w, hw⟩ := Classical.axiomOfChoice ex
  have W : ∀ i j, i < j → Walk (A i j) (v i) (v j) (w (i, j)) := fun i j h => hw (i, j) h
  have two : ∀ i j k l, i < j → k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      (w (i, j) (v k) + w (i, j) (v l) + w (k, l) (v i) + w (k, l) (v j) + before (v i) (v k) +
        before (v i) (v l) + before (v j) (v k) + before (v j) (v l)) % 2 = 0 ∧
      v j ≠ v k ∧ v j ≠ v l := by
    intro i j k l h1 h2 h3 h4 h5 h6
    have ap := apart i j k l h1 h2 h3 h4 h5 h6
    exact ⟨walk_walk ap (W i j h1) (W k l h2),
      fun e => ap _ (W i j h1).last (e ▸ (W k l h2).first),
      fun e => ap _ (W i j h1).last (e ▸ (W k l h2).last)⟩
  have four : ∀ a b c d, a < b → b < c → c < d →
      (w (a, b) (v c) + w (a, b) (v d) + w (c, d) (v a) + w (c, d) (v b) +
        w (a, c) (v b) + w (a, c) (v d) + w (b, d) (v a) + w (b, d) (v c) +
        w (a, d) (v b) + w (a, d) (v c) + w (b, c) (v a) + w (b, c) (v d)) % 2 = 1 := by
    intro a b c d h1 h2 h3
    have x := two a b c d h1 h3 (by omega) (by omega) (by omega) (by omega)
    have y := two a c b d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have z := two a d b c (by omega) h2 (by omega) (by omega) (by omega) (by omega)
    have bc := before_swap x.2.1
    have bd := before_swap x.2.2
    have cd := before_swap y.2.2
    omega
  have e1 := four 0 1 2 3 (by decide) (by decide) (by decide)
  have e2 := four 0 1 2 4 (by decide) (by decide) (by decide)
  have e3 := four 0 1 3 4 (by decide) (by decide) (by decide)
  have e4 := four 0 2 3 4 (by decide) (by decide) (by decide)
  have e5 := four 1 2 3 4 (by decide) (by decide) (by decide)
  omega

/-- `A` is connected by unit steps. -/
def Joined (A : Pt → Prop) : Prop := ∀ p q, A p → A q → Reach A p q

/-- **Five regions in the plane grid.** There are no five connected sets `B i` with ten connected
sets `C i j`, one for every two of them, such that `C i j` meets `B i` and `B j` and two of the
fifteen sets meet only if the problem asks for it or if they are two connectors with a common
end. -/
theorem five_regions (B : Fin 5 → Pt → Prop) (C : Fin 5 → Fin 5 → Pt → Prop)
    (joinB : ∀ i, Joined (B i)) (joinC : ∀ i j, i < j → Joined (C i j))
    (left : ∀ i j, i < j → ∃ t, B i t ∧ C i j t) (right : ∀ i j, i < j → ∃ t, B j t ∧ C i j t)
    (apartB : ∀ i j, i ≠ j → ∀ t, B i t → ¬ B j t)
    (apartBC : ∀ i j k, i < j → k ≠ i → k ≠ j → ∀ t, B k t → ¬ C i j t)
    (apartC : ∀ i j k l, i < j → k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      ∀ t, C i j t → ¬ C k l t) : False := by
  have some : ∀ i, ∃ t, B i t := by
    intro i
    by_cases h : i < 4
    · obtain ⟨t, ht, _⟩ := left i 4 h
      exact ⟨t, ht⟩
    · obtain ⟨t, ht, _⟩ := right 0 i (by omega)
      exact ⟨t, ht⟩
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice some
  refine no_drawing v (fun i j t => B i t ∨ B j t ∨ C i j t) ?_ ?_
  · intro i j h
    obtain ⟨s, hs, hs'⟩ := left i j h
    obtain ⟨t, ht, ht'⟩ := right i j h
    exact (((joinB i _ _ (hv i) hs).mono fun _ a => Or.inl a).trans
      ((joinC i j h _ _ hs' ht').mono fun _ a => Or.inr (Or.inr a))).trans
      ((joinB j _ _ ht (hv j)).mono fun _ a => Or.inr (Or.inl a))
  · intro i j k l h1 h2 h3 h4 h5 h6 t a b
    rcases a with a | a | a <;> rcases b with b | b | b
    · exact apartB i k h3 t a b
    · exact apartB i l h4 t a b
    · exact apartBC k l i h2 h3 h4 t a b
    · exact apartB j k h5 t a b
    · exact apartB j l h6 t a b
    · exact apartBC k l j h2 h5 h6 t a b
    · exact apartBC i j k h1 (Ne.symm h3) (Ne.symm h5) t b a
    · exact apartBC i j l h1 (Ne.symm h4) (Ne.symm h6) t b a
    · exact apartC i j k l h1 h2 h3 h4 h5 h6 t a b

/-! ## Puzzles -/

section Puzzles

variable {V : Type}

/-- A move changes one piece and leaves all others alone. -/
def OneMove (x y : V → Bool) : Prop := ∃ i, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j

/-- A route of `k` moves through the positions that `R` allows. -/
inductive Route (R : (V → Bool) → Prop) (x : V → Bool) : Nat → (V → Bool) → Prop
  | stay : R x → Route R x 0 x
  | move {k : Nat} {y z : V → Bool} : Route R x k y → OneMove y z → R z → Route R x (k + 1) z

/-- One or two pieces are pushed in: some piece is in, and no three different pieces are in. -/
def OneOrTwo (x : V → Bool) : Prop :=
  (∃ i, x i = true) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → x i = true → x j = true → x k = true → False

/-- Exactly `m` pieces differ between two positions. -/
def Differ (m : Nat) (x y : V → Bool) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.length = m ∧ ∀ i, i ∈ l ↔ y i ≠ x i

/-- `OneOrTwo` means what its name says. Exactly one piece or exactly two pieces are in. -/
theorem one_or_two_iff (x : V → Bool) :
    OneOrTwo x ↔ Differ 1 (fun _ => false) x ∨ Differ 2 (fun _ => false) x := by
  constructor
  · rintro ⟨⟨i, hi⟩, three⟩
    by_cases c : ∃ j, j ≠ i ∧ x j = true
    · obtain ⟨j, ji, hj⟩ := c
      refine Or.inr ⟨[i, j], by simp [Ne.symm ji], rfl, fun k => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, ne_eq, Bool.not_eq_false]
      constructor
      · rintro (rfl | rfl) <;> assumption
      · intro hk
        by_cases ki : k = i
        · exact Or.inl ki
        · by_cases kj : k = j
          · exact Or.inr kj
          · exact (three i j k (Ne.symm ji) (Ne.symm ki) (Ne.symm kj) hi hj hk).elim
    · refine Or.inl ⟨[i], by simp, rfl, fun k => ?_⟩
      simp only [List.mem_singleton, ne_eq, Bool.not_eq_false]
      constructor
      · rintro rfl
        exact hi
      · intro hk
        exact Classical.byContradiction fun ki => c ⟨k, ki, hk⟩
  · rintro (⟨l, _, len, mem⟩ | ⟨l, _, len, mem⟩)
    · match l, len with
      | [i], _ =>
        simp only [List.mem_singleton, ne_eq, Bool.not_eq_false] at mem
        refine ⟨⟨i, (mem i).1 rfl⟩, fun a b c ab _ _ ha hb _ => ab ?_⟩
        rw [(mem a).2 ha, (mem b).2 hb]
    · match l, len with
      | [i, j], _ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, ne_eq, Bool.not_eq_false] at mem
        refine ⟨⟨i, (mem i).1 (Or.inl rfl)⟩, fun a b c ab ac bc ha hb hc => ?_⟩
        rcases (mem a).2 ha with rfl | rfl <;> rcases (mem b).2 hb with rfl | rfl <;>
          rcases (mem c).2 hc with rfl | rfl <;>
          first
            | exact ab rfl
            | exact ac rfl
            | exact bc rfl

end Puzzles

/-! ## Boxes with plates and one loose key -/

/-- A set of unit cells of space. -/
abbrev Cells := Int → Int → Int → Prop

/-- Where a part is: how far it has moved from its starting place along the three axes. -/
structure Place where
  x : Int
  y : Int
  z : Int

/-- The part `C` moved to the place `p` stays inside `room`. -/
def Fits (room C : Cells) (p : Place) : Prop :=
  ∀ x y z, C x y z → room (x + p.x) (y + p.y) (z + p.z)

/-- The part `C` at the place `p` and the part `D` at the place `q` share no cell. -/
def Apart (C : Cells) (p : Place) (D : Cells) (q : Place) : Prop :=
  ∀ x y z, C (x - p.x) (y - p.y) (z - p.z) → ¬ D (x - q.x) (y - q.y) (z - q.z)

/-- The three axes of space. -/
inductive Axis
  | x | y | z
  deriving DecidableEq

/-- The place `p` moved by `t` cells along the axis `a`. -/
def Place.slide (p : Place) (a : Axis) (t : Int) : Place :=
  match a with
  | .x => ⟨p.x + t, p.y, p.z⟩
  | .y => ⟨p.x, p.y + t, p.z⟩
  | .z => ⟨p.x, p.y, p.z + t⟩

/-- A box with one plate for every piece and one loose key. All shapes are arbitrary sets of
cells. `room` is the empty space of the box. Plate `i` slides along `axis i`, and pushing it in
moves it by `stroke i` cells. A negative number means the other direction. -/
structure Machine (V : Type) where
  room : Cells
  plate : V → Cells
  axis : V → Axis
  stroke : V → Int
  key : Cells

namespace Machine

variable {V : Type}

/-- The place of plate `i` when it is in (`true`) or out (`false`). -/
def spot (M : Machine V) (i : V) : Bool → Place
  | true => Place.slide ⟨0, 0, 0⟩ (M.axis i) (M.stroke i)
  | false => ⟨0, 0, 0⟩

/-- All parts fit: the plates show the position `x` and the key is at the place `h`. -/
structure Legal (M : Machine V) (x : V → Bool) (h : Place) : Prop where
  plates_fit : ∀ i, Fits M.room (M.plate i) (M.spot i (x i))
  key_fits : Fits M.room M.key h
  plates_apart : ∀ i j, i ≠ j → Apart (M.plate i) (M.spot i (x i)) (M.plate j) (M.spot j (x j))
  key_apart : ∀ i, Apart (M.plate i) (M.spot i (x i)) M.key h

end Machine

/-- A step leads from a position and a place of the key to another position and place. -/
abbrev Step (V : Type) := (V → Bool) → Place → (V → Bool) → Place → Prop

section Play

variable {V : Type}

/-- One part moves alone. Either the key slides by one cell or one plate goes to its other
place. -/
def Alone : Step V := fun x h y g =>
  (y = x ∧ ∃ a t, (t = 1 ∨ t = -1) ∧ g = h.slide a t) ∨ (OneMove x y ∧ g = h)

/-- A group of parts slides by one cell. All of them move in the same direction. The group may hold
the key and any number of plates. -/
def Together (M : Machine V) : Step V := fun x h y g =>
  ∃ a t, (t = 1 ∨ t = -1) ∧ (g = h ∨ g = h.slide a t) ∧
    ∀ i, y i = x i ∨ M.spot i (y i) = (M.spot i (x i)).slide a t

/-- A play of the box with steps from `S`. The number counts the visible moves. A step that only
moves the key is free, and a step that moves `m` plates counts as `m` visible moves. -/
inductive Play (M : Machine V) (S : Step V) (x : V → Bool) (h : Place) :
    Nat → (V → Bool) → Place → Prop
  | stay : M.Legal x h → Play M S x h 0 x h
  | step {k m : Nat} {y z : V → Bool} {g g' : Place} : Play M S x h k y g → S y g z g' →
      Differ m y z → M.Legal z g' → Play M S x h (k + m) z g'

/-- The box is the same puzzle as `R`. Its readable positions are the allowed ones. From every
legal state to every other one there is a play with exactly `k` visible moves if and only if the
puzzle has a route with `k` moves. -/
structure SamePuzzle (R : (V → Bool) → Prop) (M : Machine V) (S : Step V) : Prop where
  positions : ∀ x, R x ↔ ∃ h, M.Legal x h
  solutions : ∀ k x h y g, M.Legal x h → M.Legal y g → (Play M S x h k y g ↔ Route R x k y)

end Play

/-! ## The key and the plates move together -/

theorem slide_slide (p : Place) (a : Axis) (t : Int) : (p.slide a t).slide a (-t) = p := by
  have e : ∀ u : Int, u + t + -t = u := fun u => by omega
  cases a <;> simp only [Place.slide, e]

theorem apart_slide {C D : Cells} {p q : Place} (a : Axis) (t : Int) (h : Apart C p D q) :
    Apart C (p.slide a t) D (q.slide a t) := by
  have e : ∀ u v : Int, u - (v + t) = u - t - v := fun u v => by omega
  intro x y z c d
  cases a
  · simp only [Place.slide, e] at c d
    exact h _ _ _ c d
  · simp only [Place.slide, e] at c d
    exact h _ _ _ c d
  · simp only [Place.slide, e] at c d
    exact h _ _ _ c d

namespace Machine

variable {V : Type} {M : Machine V}

/-- Plate `i` at its place `s` leaves room for the key at `h`. -/
def Free (M : Machine V) (i : V) (s : Bool) (h : Place) : Prop :=
  Apart (M.plate i) (M.spot i s) M.key h

/-- Pushing in a plate and carrying the key along changes nothing between the two. -/
theorem free_in {i : V} {h g : Place} (e : g = h.slide (M.axis i) (M.stroke i))
    (f : M.Free i false h) : M.Free i true g := by
  subst e
  exact apart_slide (M.axis i) (M.stroke i) f

/-- The same for pulling it out. -/
theorem free_out {i : V} {h g : Place} (e : g = h.slide (M.axis i) (M.stroke i))
    (f : M.Free i true g) : M.Free i false h := by
  subst e
  have f' := apart_slide (M.axis i) (-M.stroke i) f
  rw [slide_slide] at f'
  have e' : (M.spot i true).slide (M.axis i) (-M.stroke i) = M.spot i false :=
    slide_slide _ _ _
  rw [e'] at f'
  exact f'

/-! ### What the positions say about the key -/

/-- The plates never touch the box or each other, wherever they stand. -/
structure Quiet (M : Machine V) : Prop where
  fit : ∀ i s, Fits M.room (M.plate i) (M.spot i s)
  apart : ∀ i j, i ≠ j → ∀ s t, Apart (M.plate i) (M.spot i s) (M.plate j) (M.spot j t)

/-- Among quiet plates only the key decides. -/
theorem Quiet.legal (q : M.Quiet) {x y : V → Bool} {h : Place} (l : M.Legal x h)
    (f : ∀ i, M.Free i (y i) h) : M.Legal y h :=
  ⟨fun i => q.fit i _, l.key_fits, fun i j e => q.apart i j e _ _, f⟩

variable [DecidableEq V]

/-- The position in which exactly the pieces `i` and `j` are in. For `i = j` it is one piece. -/
def pair (i j : V) : V → Bool := fun k => decide (k = i ∨ k = j)

theorem pair_in {i j k : V} (h : k = i ∨ k = j) : pair i j k = true := by
  simp [pair, h]

theorem pair_out {i j k : V} (h : k ≠ i) (h' : k ≠ j) : pair i j k = false := by
  simp [pair, h, h']

theorem pair_ok (i j : V) : OneOrTwo (pair i j) := by
  refine ⟨⟨i, pair_in (Or.inl rfl)⟩, ?_⟩
  intro a b c hab hac hbc ha hb hc
  simp only [pair, decide_eq_true_eq] at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    first
      | exact hab rfl
      | exact hac rfl
      | exact hbc rfl

/-- If all positions with one or two pieces in are legal, then the plates are quiet. For every two
plates the four joint places all occur in such positions. -/
theorem quiet (ok : ∀ x, OneOrTwo x → ∃ h, M.Legal x h) (third : ∀ i j : V, ∃ k, i ≠ k ∧ j ≠ k) :
    M.Quiet := by
  constructor
  · intro i s
    cases s
    · obtain ⟨k, hk, _⟩ := third i i
      obtain ⟨h, l⟩ := ok _ (pair_ok k k)
      have := l.plates_fit i
      rwa [pair_out hk hk] at this
    · obtain ⟨h, l⟩ := ok _ (pair_ok i i)
      have := l.plates_fit i
      rwa [pair_in (Or.inl rfl)] at this
  · intro i j e s t
    cases s <;> cases t
    · obtain ⟨k, hi, hj⟩ := third i j
      obtain ⟨h, l⟩ := ok _ (pair_ok k k)
      have := l.plates_apart i j e
      rwa [pair_out hi hi, pair_out hj hj] at this
    · obtain ⟨h, l⟩ := ok _ (pair_ok j j)
      have := l.plates_apart i j e
      rwa [pair_out e e, pair_in (Or.inl rfl)] at this
    · obtain ⟨h, l⟩ := ok _ (pair_ok i i)
      have := l.plates_apart i j e
      rwa [pair_in (Or.inl rfl), pair_out (Ne.symm e) (Ne.symm e)] at this
    · obtain ⟨h, l⟩ := ok _ (pair_ok i j)
      have := l.plates_apart i j e
      rwa [pair_in (Or.inl rfl), pair_in (Or.inr rfl)] at this

/-- **At most one plate is free to move.** If the key leaves room for two plates in both of their
places, both can be pulled out and both can be pushed in. One of the two results has no piece in
or three pieces in. -/
theorem two_free (q : M.Quiet) (ok : ∀ x h, M.Legal x h → OneOrTwo x) {x : V → Bool} {h : Place}
    {i j : V} (e : i ≠ j) (l : M.Legal x h) (fi : ∀ s, M.Free i s h) (fj : ∀ s, M.Free j s h) :
    False := by
  have put : ∀ s, M.Legal (fun k => if k = i ∨ k = j then s else x k) h := by
    intro s
    refine q.legal l fun k => ?_
    by_cases hk : k = i ∨ k = j
    · simp only [if_pos hk]
      rcases hk with rfl | rfl
      · exact fi s
      · exact fj s
    · simp only [if_neg hk]
      exact l.key_apart k
  obtain ⟨⟨k, hk⟩, _⟩ := ok _ _ (put false)
  by_cases c : k = i ∨ k = j
  · simp [c] at hk
  · simp only [if_neg c] at hk
    refine (ok _ _ (put true)).2 i j k e (fun e => c (Or.inl e.symm)) (fun e => c (Or.inr e.symm))
      (by simp) (by simp) ?_
    simp only [if_neg c]
    exact hk

/-- One place of the key never serves two positions with four different pieces. -/
theorem apart_pairs (q : M.Quiet) (ok : ∀ x h, M.Legal x h → OneOrTwo x) {i j k l : V}
    (h1 : i ≠ k) (h2 : i ≠ l) (h3 : j ≠ k) {h : Place}
    (a : M.Legal (pair i j) h) (b : M.Legal (pair k l) h) : False := by
  have ai := a.key_apart i
  have ak := a.key_apart k
  have bi := b.key_apart i
  have bk := b.key_apart k
  rw [pair_in (Or.inl rfl)] at ai bk
  rw [pair_out h1 h2] at bi
  rw [pair_out (Ne.symm h1) (Ne.symm h3)] at ak
  exact two_free q ok h1 a (fun s => by cases s <;> assumption) (fun s => by cases s <;> assumption)

/-! ### No step along a crowded axis -/

omit [DecidableEq V] in
/-- When the key slides by one cell along the axis of a plate and the plate fits before and after,
then the plate is free in both places before the step or after it. -/
theorem free_twice {i : V} {h g : Place} {a : Axis} {t : Int} {s : Bool} (hi : M.axis i = a)
    (short : M.stroke i = 1 ∨ M.stroke i = -1) (ht : t = 1 ∨ t = -1) (e : g = h.slide a t)
    (fh : M.Free i s h) (fg : M.Free i s g) :
    (∀ s, M.Free i s h) ∨ (∀ s, M.Free i s g) := by
  subst hi
  have e' : h = g.slide (M.axis i) (-t) := by rw [e, slide_slide]
  by_cases c : M.stroke i = t
  · rw [← c] at e
    cases s
    · exact Or.inr fun s => by
        cases s
        · exact fg
        · exact free_in e fh
    · exact Or.inl fun s => by
        cases s
        · exact free_out e fg
        · exact fh
  · have c' : M.stroke i = -t := by omega
    rw [← c'] at e'
    cases s
    · exact Or.inl fun s => by
        cases s
        · exact fh
        · exact free_in e' fg
    · exact Or.inr fun s => by
        cases s
        · exact free_out e' fh
        · exact fg

/-- **The key never slides along an axis with three plates.** -/
theorem no_slide (q : M.Quiet) (ok : ∀ x h, M.Legal x h → OneOrTwo x)
    (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1) {x : V → Bool} {h g : Place} {a : Axis} {t : Int}
    (ht : t = 1 ∨ t = -1) (e : g = h.slide a t) (lh : M.Legal x h) (lg : M.Legal x g)
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ai : M.axis i = a) (aj : M.axis j = a) (ak : M.axis k = a) : False := by
  have f : ∀ i, M.axis i = a → (∀ s, M.Free i s h) ∨ (∀ s, M.Free i s g) := fun i hi =>
    free_twice hi (short i) ht e (lh.key_apart i) (lg.key_apart i)
  rcases f i ai with hi | hi <;> rcases f j aj with hj | hj
  · exact two_free q ok hij lh hi hj
  · rcases f k ak with hk | hk
    · exact two_free q ok hik lh hi hk
    · exact two_free q ok hjk lg hj hk
  · rcases f k ak with hk | hk
    · exact two_free q ok hjk lh hj hk
    · exact two_free q ok hik lg hi hk
  · exact two_free q ok hij lg hi hj

/-- **No plate carries the key along when a second plate moves the same way.** Here plate `i` is
pushed in and takes the key with it, and plate `u` has the same axis and the same direction. -/
theorem no_carry (q : M.Quiet) (ok : ∀ x h, M.Legal x h → OneOrTwo x) {x y : V → Bool}
    {h g : Place} {i u : V} (hu : u ≠ i) (au : M.axis u = M.axis i) (su : M.stroke u = M.stroke i)
    (lx : M.Legal x h) (ly : M.Legal y g) (e : g = h.slide (M.axis i) (M.stroke i))
    (xi : x i = false) (yi : y i = true) (same : ∀ j, j ≠ i → y j = x j) : False := by
  have e' : g = h.slide (M.axis u) (M.stroke u) := by rw [au, su]; exact e
  have put : ∀ (z : V → Bool) (p : Place), M.Legal z p → (∀ s, M.Free u s p) →
      ∀ s, M.Legal (fun k => if k = u then s else z k) p := by
    intro z p l f s
    refine q.legal l fun k => ?_
    by_cases hk : k = u
    · simp only [if_pos hk]
      rw [hk]
      exact f s
    · simp only [if_neg hk]
      exact l.key_apart k
  cases xu : x u
  · -- Plate `u` is out. It can be pushed in after the step.
    have f : ∀ s, M.Free u s g := by
      intro s
      cases s
      · have := ly.key_apart u
        rwa [same u hu, xu] at this
      · have := lx.key_apart u
        rw [xu] at this
        exact free_in e' this
    obtain ⟨⟨k, hk⟩, _⟩ := ok x h lx
    have ku : k ≠ u := fun c => by rw [c, xu] at hk; cases hk
    have ki : k ≠ i := fun c => by rw [c, xi] at hk; cases hk
    refine (ok _ _ (put y g ly f true)).2 i u k (Ne.symm hu) (Ne.symm ki) (Ne.symm ku) ?_ ?_ ?_
    · simp only [if_neg (Ne.symm hu)]
      exact yi
    · simp
    · simp only [if_neg ku]
      rw [same k ki]
      exact hk
  · -- Plate `u` is in. It can be pulled out before the step.
    have f : ∀ s, M.Free u s h := by
      intro s
      cases s
      · have := ly.key_apart u
        rw [same u hu, xu] at this
        exact free_out e' this
      · have := lx.key_apart u
        rwa [xu] at this
    obtain ⟨⟨k, hk⟩, _⟩ := ok _ _ (put x h lx f false)
    have ku : k ≠ u := fun c => by simp [c] at hk
    simp only [if_neg ku] at hk
    have ki : k ≠ i := fun c => by rw [c, xi] at hk; cases hk
    refine (ok y g ly).2 i u k (Ne.symm hu) (Ne.symm ki) (Ne.symm ku) yi ?_ ?_
    · rw [same u hu]
      exact xu
    · rw [same k ki]
      exact hk

end Machine

/-! ## The key lives in a plane -/

/-- The coordinate of a place along an axis. -/
def Place.along (p : Place) : Axis → Int
  | .x => p.x
  | .y => p.y
  | .z => p.z

/-- The other two coordinates of a place. -/
def Place.flat (p : Place) : Axis → Pt
  | .x => (p.y, p.z)
  | .y => (p.x, p.z)
  | .z => (p.x, p.y)

theorem place_eq {p q : Place} (a : Axis) (h : p.along a = q.along a) (f : p.flat a = q.flat a) :
    p = q := by
  cases p
  cases q
  cases a <;> simp only [Place.along, Place.flat, Prod.mk.injEq] at h f <;>
    simp only [Place.mk.injEq] <;> simp only [h, f, and_self]

theorem slide_flat (p : Place) {a b : Axis} {t : Int} (ht : t = 1 ∨ t = -1) (h : b ≠ a) :
    (p.slide b t).along a = p.along a ∧ Near (p.flat a) ((p.slide b t).flat a) := by
  cases a <;> cases b <;> first
    | exact absurd rfl h
    | refine ⟨rfl, ?_⟩
      simp only [Place.slide, Place.flat, Near, true_and]
      omega

section Trace

variable {V : Type} {M : Machine V} {S : Step V}

/-- The shadow of the key over the position `x`, along the axis `a` and at the height `c`. -/
def Shade (M : Machine V) (a : Axis) (c : Int) (x : V → Bool) : Pt → Prop :=
  fun p => ∃ h, M.Legal x h ∧ h.along a = c ∧ h.flat a = p

theorem differ_zero {x y : V → Bool} (d : Differ 0 x y) : y = x := by
  obtain ⟨l, _, len, mem⟩ := d
  have e : l = [] := List.length_eq_zero.mp len
  subst e
  funext i
  cases hx : x i <;> cases hy : y i
  · rfl
  · exact absurd ((mem i).2 (by rw [hx, hy]; decide)) (List.not_mem_nil i)
  · exact absurd ((mem i).2 (by rw [hx, hy]; decide)) (List.not_mem_nil i)
  · rfl

/-- Without a visible move the position stays the same. -/
theorem Play.still {x y : V → Bool} {h g : Place} {k : Nat} (P : Play M S x h k y g) :
    k = 0 → y = x := by
  induction P with
  | stay _ => exact fun _ => rfl
  | @step k m _ _ _ _ _ _ d _ ih =>
    intro e
    have hm : m = 0 := by omega
    subst hm
    rw [differ_zero d]
    exact ih (by omega)

theorem Play.legal {x y : V → Bool} {h g : Place} {k : Nat} (P : Play M S x h k y g) :
    M.Legal y g := by
  cases P with
  | stay l => exact l
  | step _ _ _ l => exact l

/-- **The shadow of a play with at most one visible move is a walk.** The hypothesis `level` says
that no step of such a play moves the key along the axis `a`. -/
theorem Play.trace {a : Axis} {Near1 : (V → Bool) → (V → Bool) → Prop} (refl : ∀ x, Near1 x x)
    (level : ∀ x h y g, M.Legal x h → M.Legal y g → S x h y g → Near1 x y →
      g.along a = h.along a ∧ (g.flat a = h.flat a ∨ Near (h.flat a) (g.flat a)))
    {x y : V → Bool} {h g : Place} {k : Nat} (P : Play M S x h k y g) :
    k ≤ 1 → Near1 x y → g.along a = h.along a ∧
      Reach (fun t => Shade M a (h.along a) x t ∨ Shade M a (h.along a) y t)
        (h.flat a) (g.flat a) := by
  induction P with
  | stay l => exact fun _ _ => ⟨rfl, .stop (Or.inl ⟨h, l, rfl, rfl⟩)⟩
  | @step k m y z g g' P s d l ih =>
    intro hk c
    have lg := P.legal
    have go : Near1 x y → k ≤ 1 → Near1 y z → (y = x ∨ y = z) → g'.along a = h.along a ∧
        Reach (fun t => Shade M a (h.along a) x t ∨ Shade M a (h.along a) z t)
          (h.flat a) (g'.flat a) := by
      intro c' hk' c'' e
      obtain ⟨e1, r1⟩ := ih hk' c'
      obtain ⟨e2, r2⟩ := level y g z g' lg l s c''
      have r1' : Reach (fun t => Shade M a (h.along a) x t ∨ Shade M a (h.along a) z t)
          (h.flat a) (g.flat a) := by
        refine r1.mono fun t ht => ?_
        rcases e with rfl | rfl
        · exact Or.inl (ht.elim id id)
        · exact ht
      refine ⟨e2.trans e1, ?_⟩
      rcases r2 with r2 | r2
      · rw [r2]
        exact r1'
      · exact .step r1' r2 (Or.inr ⟨g', l, e2.trans e1, rfl⟩)
    by_cases hm : m = 0
    · subst hm
      have e := differ_zero d
      subst e
      exact go c (by omega) (refl _) (Or.inr rfl)
    · have e := P.still (by omega)
      subst e
      exact go (refl _) (by omega) c (Or.inl rfl)

/-- The two positions are equal, or they differ in exactly one of the chosen plates. -/
def Touch {m : Nat} (p : Fin m → V) (x y : V → Bool) : Prop :=
  y = x ∨ ∃ n, y (p n) ≠ x (p n) ∧ ∀ j, j ≠ p n → y j = x j

/-- **Five plates are enough for a contradiction** when no step between equal or neighbouring
positions of these plates moves the key along the axis `a`. -/
theorem five_plates [DecidableEq V] (same : SamePuzzle OneOrTwo M S) (q : M.Quiet) (a : Axis)
    (p : Fin 5 → V) (inj : ∀ i j, i ≠ j → p i ≠ p j)
    (level : ∀ x h y g, M.Legal x h → M.Legal y g → S x h y g → Touch p x y →
      g.along a = h.along a ∧ (g.flat a = h.flat a ∨ Near (h.flat a) (g.flat a))) : False := by
  have ok : ∀ x h, M.Legal x h → OneOrTwo x := fun x h l => (same.positions x).2 ⟨h, l⟩
  have some : ∀ i j : Fin 5, ∃ h, M.Legal (Machine.pair (p i) (p j)) h := fun i j =>
    (same.positions _).1 (Machine.pair_ok _ _)
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun i : Fin 5 => some i i
  -- A play that pushes in one more plate, and a play that pulls one out.
  have walk : ∀ i j i' j' : Fin 5, ∀ h g,
      M.Legal (Machine.pair (p i) (p j)) h → M.Legal (Machine.pair (p i') (p j')) g →
      (∃ n, Machine.pair (p i') (p j') (p n) ≠ Machine.pair (p i) (p j) (p n) ∧
        ∀ k, k ≠ p n → Machine.pair (p i') (p j') k = Machine.pair (p i) (p j) k) →
      g.along a = h.along a ∧
        Reach (fun t => Shade M a (h.along a) (Machine.pair (p i) (p j)) t ∨
          Shade M a (h.along a) (Machine.pair (p i') (p j')) t) (h.flat a) (g.flat a) := by
    intro i j i' j' h g lh lg one
    have P := (same.solutions 1 _ h _ g lh lg).2
      (.move (.stay (Machine.pair_ok _ _)) ⟨_, one.choose_spec⟩ (Machine.pair_ok _ _))
    exact P.trace (Near1 := Touch p) (fun _ => Or.inl rfl) level (Nat.le_refl 1) (Or.inr one)
  have up : ∀ i j : Fin 5, i ≠ j →
      ∃ n, Machine.pair (p i) (p j) (p n) ≠ Machine.pair (p i) (p i) (p n) ∧
        ∀ k, k ≠ p n → Machine.pair (p i) (p j) k = Machine.pair (p i) (p i) k := by
    intro i j e
    refine ⟨j, ?_, fun k hk => by simp [Machine.pair, hk]⟩
    rw [Machine.pair_in (Or.inr rfl), Machine.pair_out (inj j i e.symm) (inj j i e.symm)]
    decide
  have down : ∀ i j : Fin 5, i ≠ j →
      ∃ n, Machine.pair (p j) (p j) (p n) ≠ Machine.pair (p i) (p j) (p n) ∧
        ∀ k, k ≠ p n → Machine.pair (p j) (p j) k = Machine.pair (p i) (p j) k := by
    intro i j e
    refine ⟨i, ?_, fun k hk => by simp [Machine.pair, hk]⟩
    rw [Machine.pair_in (Or.inl rfl), Machine.pair_out (inj i j e) (inj i j e)]
    decide
  -- All places of the key have the same height.
  have high : ∀ i j : Fin 5, i ≠ j → (f j).along a = (f i).along a := by
    intro i j e
    obtain ⟨g, lg⟩ := some i j
    exact ((walk i j j j g (f j) lg (hf j) (down i j e)).1).trans
      (walk i i i j (f i) g (hf i) lg (up i j e)).1
  have high0 : ∀ i : Fin 5, (f i).along a = (f 0).along a := by
    intro i
    by_cases e : 0 = i
    · rw [← e]
    · exact high 0 i e
  refine no_drawing (fun i => (f i).flat a)
    (fun n m t => ∃ i j, (i = n ∨ i = m) ∧ (j = n ∨ j = m) ∧
      Shade M a ((f 0).along a) (Machine.pair (p i) (p j)) t) ?_ ?_
  · intro i j lt
    have e : i ≠ j := by omega
    obtain ⟨g, lg⟩ := some i j
    obtain ⟨e1, r1⟩ := walk i i i j (f i) g (hf i) lg (up i j e)
    obtain ⟨_, r2⟩ := walk i j j j g (f j) lg (hf j) (down i j e)
    rw [high0] at r1 e1
    rw [e1] at r2
    refine (r1.mono ?_).trans (r2.mono ?_)
    · rintro t (h | h)
      · exact ⟨i, i, Or.inl rfl, Or.inl rfl, h⟩
      · exact ⟨i, j, Or.inl rfl, Or.inr rfl, h⟩
    · rintro t (h | h)
      · exact ⟨i, j, Or.inl rfl, Or.inr rfl, h⟩
      · exact ⟨j, j, Or.inr rfl, Or.inr rfl, h⟩
  · rintro i j k l _ _ hik hil hjk hjl t ⟨b, c, hb, hc, h, lh, a1, f1⟩ ⟨d, e, hd, he, g, lg, a2, f2⟩
    have same_place : h = g := place_eq a (a1.trans a2.symm) (f1.trans f2.symm)
    subst same_place
    refine Machine.apart_pairs q ok (inj b d ?_) (inj b e ?_) (inj c d ?_) lh lg
    · rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> assumption
    · rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;> assumption
    · rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> assumption

/-! ### Which steps keep the height -/

/-- Three different plates slide along the axis `a`. -/
def Crowded (M : Machine V) (a : Axis) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ M.axis i = a ∧ M.axis j = a ∧ M.axis k = a

/-- When single parts move, the key never moves along a crowded axis. -/
theorem level_alone [DecidableEq V] (q : M.Quiet) (ok : ∀ x h, M.Legal x h → OneOrTwo x)
    (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1) {a : Axis} (three : Crowded M a)
    {x y : V → Bool} {h g : Place} (lx : M.Legal x h) (ly : M.Legal y g) (s : Alone x h y g) :
    g.along a = h.along a ∧ (g.flat a = h.flat a ∨ Near (h.flat a) (g.flat a)) := by
  obtain ⟨i, j, k, hij, hik, hjk, ai, aj, ak⟩ := three
  rcases s with ⟨rfl, b, t, ht, e⟩ | ⟨_, rfl⟩
  · by_cases hb : b = a
    · subst hb
      exact (Machine.no_slide q ok short ht e lx ly hij hik hjk ai aj ak).elim
    · rw [e]
      exact ⟨(slide_flat h ht hb).1, Or.inr (slide_flat h ht hb).2⟩
  · exact ⟨rfl, Or.inl rfl⟩

theorem slide_inj {p : Place} {a b : Axis} {s t : Int} (hs : s ≠ 0)
    (e : p.slide a s = p.slide b t) : a = b ∧ s = t := by
  cases a <;> cases b <;> simp only [Place.slide, Place.mk.injEq] at e <;>
    first
      | exact ⟨rfl, by omega⟩
      | exact absurd e.1 (by omega)
      | exact absurd e.2.1 (by omega)
      | exact absurd e.2.2 (by omega)

/-- When groups of parts move together, the key still never moves along a crowded axis, as long as
every chosen plate on that axis has a companion that moves the same way. -/
theorem level_together [DecidableEq V] (q : M.Quiet) (ok : ∀ x h, M.Legal x h → OneOrTwo x)
    (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1) {a : Axis} (three : Crowded M a)
    {m : Nat} (p : Fin m → V)
    (friend : ∀ n, M.axis (p n) = a →
      ∃ u, u ≠ p n ∧ M.axis u = M.axis (p n) ∧ M.stroke u = M.stroke (p n))
    {x y : V → Bool} {h g : Place} (lx : M.Legal x h) (ly : M.Legal y g)
    (s : Together M x h y g) (near : Touch p x y) :
    g.along a = h.along a ∧ (g.flat a = h.flat a ∨ Near (h.flat a) (g.flat a)) := by
  obtain ⟨i, j, k, hij, hik, hjk, ai, aj, ak⟩ := three
  obtain ⟨b, t, ht, e | e, move⟩ := s
  · rw [e]
    exact ⟨rfl, Or.inl rfl⟩
  by_cases hb : b = a
  · subst hb
    exfalso
    rcases near with rfl | ⟨n, hn, rest⟩
    · exact Machine.no_slide q ok short ht e lx ly hij hik hjk ai aj ak
    · have mv := (move (p n)).resolve_left hn
      have nz : M.stroke (p n) ≠ 0 := by have := short (p n); omega
      cases hx : x (p n) <;> cases hy : y (p n)
      · exact hn (by rw [hx, hy])
      · -- The plate goes in and carries the key along.
        rw [hx, hy] at mv
        obtain ⟨e1, e2⟩ := slide_inj nz mv
        obtain ⟨u, hu, au, su⟩ := friend n e1
        rw [← e1, ← e2] at e
        exact Machine.no_carry q ok hu au su lx ly e hx hy rest
      · -- The plate comes out and carries the key along.
        rw [hx, hy] at mv
        have back : Place.slide ⟨0, 0, 0⟩ (M.axis (p n)) (M.stroke (p n)) =
            Place.slide ⟨0, 0, 0⟩ b (-t) := by
          have mv' : (⟨0, 0, 0⟩ : Place) =
              (Place.slide ⟨0, 0, 0⟩ (M.axis (p n)) (M.stroke (p n))).slide b t := mv
          have := slide_slide (Place.slide ⟨0, 0, 0⟩ (M.axis (p n)) (M.stroke (p n))) b t
          rw [← mv'] at this
          exact this.symm
        obtain ⟨e1, e2⟩ := slide_inj nz back
        obtain ⟨u, hu, au, su⟩ := friend n e1
        have e' : h = g.slide (M.axis (p n)) (M.stroke (p n)) := by
          rw [e1, e2, e, slide_slide]
        exact Machine.no_carry q ok hu au su ly lx e' hy hx fun j hj => (rest j hj).symm
      · exact hn (by rw [hx, hy])
  · rw [e]
    exact ⟨(slide_flat h ht hb).1, Or.inr (slide_flat h ht hb).2⟩

/-! ### Three plates share an axis -/

theorem three_members {W : Type} {l : List W} (nd : l.Nodup) (h : 3 ≤ l.length) :
    ∃ i j k, i ∈ l ∧ j ∈ l ∧ k ∈ l ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  match l, nd, h with
  | i :: j :: k :: _, nd, _ =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at nd
    exact ⟨i, j, k, by simp, by simp, by simp, nd.1.1, nd.1.2.1, nd.2.1.1⟩

theorem axis_count {W : Type} (f : W → Axis) (l : List W) :
    (l.filter fun i => decide (f i = .x)).length + (l.filter fun i => decide (f i = .y)).length +
      (l.filter fun i => decide (f i = .z)).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : f i <;> simp [h] <;> omega

/-- Seven plates put three on one axis. When one axis is not used, five plates do. -/
theorem crowded (M : Machine V) (l : List V) (nd : l.Nodup)
    (h : 7 ≤ l.length ∨ 5 ≤ l.length ∧ ∃ b, ∀ i, M.axis i ≠ b) : ∃ a, Crowded M a := by
  have many : ∀ a : Axis, 3 ≤ (l.filter fun i => decide (M.axis i = a)).length →
      ∃ a, Crowded M a := by
    intro a h3
    obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := three_members (nd.filter _) h3
    simp only [List.mem_filter, decide_eq_true_eq] at hi hj hk
    exact ⟨a, i, j, k, hij, hik, hjk, hi.2, hj.2, hk.2⟩
  have sum := axis_count M.axis l
  have some : 3 ≤ (l.filter fun i => decide (M.axis i = .x)).length ∨
      3 ≤ (l.filter fun i => decide (M.axis i = .y)).length ∨
      3 ≤ (l.filter fun i => decide (M.axis i = .z)).length := by
    rcases h with h | ⟨h, b, hb⟩
    · omega
    · have none : (l.filter fun i => decide (M.axis i = b)).length = 0 := by
        rw [List.length_eq_zero, List.eq_nil_iff_forall_not_mem]
        intro i hi
        simp only [List.mem_filter, decide_eq_true_eq] at hi
        exact hb i hi.2
      cases b <;> omega
  rcases some with h | h | h
  · exact many _ h
  · exact many _ h
  · exact many _ h

/-- On an axis with three plates, every plate but one has a companion that moves the same way. -/
theorem friends {M : Machine V} (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1) {a : Axis}
    (three : Crowded M a) : ∃ b, ∀ i, i ≠ b → M.axis i = a →
      ∃ u, u ≠ i ∧ M.axis u = M.axis i ∧ M.stroke u = M.stroke i := by
  obtain ⟨j, k, l, hjk, hjl, hkl, aj, ak, al⟩ := three
  by_cases H : ∃ b, M.axis b = a ∧ ∀ u, u ≠ b → M.axis u = a → M.stroke u ≠ M.stroke b
  · obtain ⟨b, _, lone⟩ := H
    refine ⟨b, fun i ib hi => Classical.byContradiction fun no => ?_⟩
    have third : ∃ w, w ≠ i ∧ w ≠ b ∧ M.axis w = a := by
      by_cases j1 : j = i ∨ j = b
      · by_cases k1 : k = i ∨ k = b
        · refine ⟨l, ?_, ?_, al⟩ <;> rintro rfl <;> rcases j1 with rfl | rfl <;>
            rcases k1 with rfl | rfl <;> first
              | exact hjl rfl
              | exact hkl rfl
              | exact hjk rfl
        · exact ⟨k, fun e => k1 (Or.inl e), fun e => k1 (Or.inr e), ak⟩
      · exact ⟨j, fun e => j1 (Or.inl e), fun e => j1 (Or.inr e), aj⟩
    obtain ⟨w, wi, wb, aw⟩ := third
    have s1 := lone i ib hi
    have s2 := lone w wb aw
    have t1 := short i
    have t2 := short w
    have t3 := short b
    exact no ⟨w, wi, aw.trans hi.symm, by omega⟩
  · exact ⟨j, fun i _ hi => Classical.byContradiction fun no =>
      H ⟨i, hi, fun u hu au e => no ⟨u, hu, au.trans hi.symm, e⟩⟩⟩

end Trace

/-! ## One loose key is not enough -/

/-- Single parts are groups too. -/
theorem alone_together {V : Type} {M : Machine V} (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1)
    {x y : V → Bool} {h g : Place} (s : Alone x h y g) : Together M x h y g := by
  rcases s with ⟨rfl, a, t, ht, e⟩ | ⟨⟨i, hi, rest⟩, rfl⟩
  · exact ⟨a, t, ht, Or.inr e, fun _ => Or.inl rfl⟩
  · have others : ∀ b t j, (j = i → M.spot j (y j) = (M.spot j (x j)).slide b t) →
        y j = x j ∨ M.spot j (y j) = (M.spot j (x j)).slide b t := by
      intro b t j hj
      by_cases e : j = i
      · exact Or.inr (hj e)
      · exact Or.inl (rest j e)
    have s := short i
    cases hx : x i <;> cases hy : y i
    · exact absurd (by rw [hx, hy]) hi
    · refine ⟨M.axis i, M.stroke i, s, Or.inl rfl, fun j => others _ _ j ?_⟩
      rintro rfl
      rw [hx, hy]
      rfl
    · refine ⟨M.axis i, -M.stroke i, by omega, Or.inl rfl, fun j => others _ _ j ?_⟩
      rintro rfl
      rw [hx, hy]
      exact (slide_slide _ _ _).symm
    · exact absurd (by rw [hx, hy]) hi

/-- Five plates that leave out the plate `b`. -/
def leaveOut {n : Nat} (h : 6 ≤ n) (b : Fin n) (i : Fin 5) : Fin n :=
  ⟨if i.val < b.val then i.val else i.val + 1, by split <;> omega⟩

theorem leaveOut_ne {n : Nat} (h : 6 ≤ n) (b : Fin n) (i : Fin 5) : leaveOut h b i ≠ b := by
  intro e
  have := congrArg Fin.val e
  simp only [leaveOut] at this
  split at this <;> omega

theorem leaveOut_inj {n : Nat} (h : 6 ≤ n) (b : Fin n) (i j : Fin 5) (ij : i ≠ j) :
    leaveOut h b i ≠ leaveOut h b j := by
  intro e
  have := congrArg Fin.val e
  simp only [leaveOut] at this
  split at this <;> split at this <;> omega

theorem third_plate {n : Nat} (hn : 3 ≤ n) (i j : Fin n) : ∃ k, i ≠ k ∧ j ≠ k := by
  by_cases h0 : i.val ≠ 0 ∧ j.val ≠ 0
  · exact ⟨⟨0, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega⟩
  · by_cases h1 : i.val ≠ 1 ∧ j.val ≠ 1
    · exact ⟨⟨1, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega⟩
    · exact ⟨⟨2, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega⟩

/-- **One loose key is not enough.** Take seven or more plates of any shapes. Each slides by one
cell along an axis of its own. Add one loose key of any shape. Then the box is not the puzzle in
which one or two pieces are pushed in. It does not matter whether parts move one at a time or in
groups. -/
theorem one_key {n : Nat} (hn : 7 ≤ n) (M : Machine (Fin n))
    (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1) (S : Step (Fin n))
    (group : ∀ x h y g, S x h y g → Together M x h y g) : ¬ SamePuzzle OneOrTwo M S := by
  intro same
  have ok : ∀ x h, M.Legal x h → OneOrTwo x := fun x h l => (same.positions x).2 ⟨h, l⟩
  have q : M.Quiet :=
    Machine.quiet (fun x hx => (same.positions x).1 hx) (third_plate (by omega))
  obtain ⟨a, three⟩ := crowded M ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
    ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩] : List (Fin n)) (by simp) (Or.inl (by simp))
  obtain ⟨b, hb⟩ := friends short three
  exact five_plates same q a (leaveOut (by omega) b) (leaveOut_inj _ b)
    fun x h y g lx ly s near => level_together q ok short three (leaveOut (by omega) b)
      (fun i hi => hb _ (leaveOut_ne _ b i) hi) lx ly (group x h y g s) near

/-- **Fewer axes need fewer plates.** When no plate slides along one of the three axes, five plates
are enough for the same conclusion. Here parts move one at a time. -/
theorem one_key_two_axes {n : Nat} (hn : 5 ≤ n) (M : Machine (Fin n))
    (short : ∀ i, M.stroke i = 1 ∨ M.stroke i = -1) {b : Axis} (unused : ∀ i, M.axis i ≠ b) :
    ¬ SamePuzzle OneOrTwo M Alone := by
  intro same
  have ok : ∀ x h, M.Legal x h → OneOrTwo x := fun x h l => (same.positions x).2 ⟨h, l⟩
  have q : M.Quiet :=
    Machine.quiet (fun x hx => (same.positions x).1 hx) (third_plate (by omega))
  obtain ⟨a, three⟩ := crowded M ([⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
    ⟨4, by omega⟩] : List (Fin n)) (by simp) (Or.inr ⟨by simp, b, unused⟩)
  exact five_plates same q a (fun i => ⟨i.val, by omega⟩)
    (fun i j e h => e (Fin.ext (by have := congrArg Fin.val h; exact this)))
    fun _ _ _ _ lx ly s _ => level_alone q ok short three lx ly s

end OneKey

#print axioms OneKey.one_key
#print axioms OneKey.one_key_two_axes
#print axioms OneKey.five_regions
#print axioms OneKey.one_or_two_iff

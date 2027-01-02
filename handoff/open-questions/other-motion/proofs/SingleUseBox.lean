-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
A box of solid blocks with parts that work once.

Prepend `PlatesOnRods.lean`, `OneLatch.lean`, `Motion.lean` and `SingleUse.lean`.

`SingleUse.lean` says which puzzles can be played when the only thing that can't be taken back is a
given number of single-use parts. Here the same is proved for boxes of loose solid blocks that
slide. Some shown parts of the box are single-use parts. They go in and never come out again. Think
of a pin that falls into a hole, or a tab that breaks when it is pushed. All other slides are free
in both directions.

What is proved:

* `box_iff`. A finite puzzle is such a box with `k` single-use parts exactly when no route has more
  than `k` one-way moves. That `k` parts are needed holds for solid parts of any shape and number
  and for any way to read them.
* `single_use_box`. For at most N positions, N from 3 on, the box has (2k+1) N^2 + 3 (k+1) N + k - 1
  solid parts and can be made. From every arrangement it has the same solutions as the puzzle, with
  the same numbers of moves.
* `once_price`. A play with m one-way moves pushes in exactly m single-use plates of this box. So m
  plates have to be pulled out again for a reset. By `Kit.price` no machine gets by with less.

How the box works. There are k + 1 rows of plates with one plate for every position. After l
single-use plates are in, row l shows the position. A move that can be reversed turns on a second
plate in this row and turns the first one off. For a one-way move the next row is set to the new
position. The rods allow this only if the old position in row l and the new one in row l + 1 belong
to a one-way move. Then the next single-use plate goes in, and row l + 1 counts. Now row l is free,
can be cleared, and no longer holds anything back. Each row has one more plate that says that the
row is idle. It must be off in the row that counts. The rods also keep the player away from
positions for which the plates that are left would not be enough. So no plate can be wasted.

The rods follow `PlatesOnRods.lean`. Long conditions are cut up by the chain of `OneLatch.lean`.

What is not covered. That a plate never comes out again is a house rule. A tab, a drop or glue has
to do it in a real box, and its force is not treated. The single-use plates stay in the box. Nothing
turns, and sliding goes in whole steps. Hidden slides are not counted. The number of parts is not
the least possible. It follows the number of positions, which is large for most puzzles.

What was known is said in the two files `OneLatch.lean` and `SingleUse.lean`.
-/

namespace SingleUseBox
open PlatesOnRods OneLatch SingleUse
open Motion (Mech)

variable {P : Type} {n k : Nat}

/-! ### A box with parts that work once -/

section anybox

variable {V : Type}

/-- The shown parts `once i` go in and never come out again. -/
def Once (once : Fin k → V) (x y : V → Bool) : Prop := ∀ i, x (once i) = true → y (once i) = true

/-- Playing with a box in which the shown parts `once i` work once. One solid part after the other
slides by one cube. -/
def boxMech (B : Box V) (once : Fin k → V) (read : (V → Bool) → P) : Mech P where
  State := { a : B.Part → Place // B.Fits a }
  step a b := (∃ p, Slide p a.1 b.1) ∧ Once once (B.look a.1) (B.look b.1)
  look a := read (B.look a.1)

theorem tick_le : ∀ b : Bool, b.toNat ≤ 1 := by decide

theorem tick_mono : ∀ {a b : Bool}, (a = true → b = true) → a.toNat ≤ b.toNat := by decide

theorem tick_inj : ∀ {a b : Bool}, a.toNat = b.toNat → a = b := by decide

/-- In the language of `SingleUse.lean` these are `k` parts with one use each. Every other slide can
be taken back, because a solid part that has slid can slide back. -/
def boxKit (B : Box V) (once : Fin k → V) (read : (V → Bool) → P) :
    Kit (boxMech B once read) fun _ : Fin k => 1 where
  worn a i := (B.look a.1 (once i)).toNat
  limit a i := tick_le _
  keeps h i := tick_mono (h.2 i)
  back {a b} h e := by
    obtain ⟨⟨p, s⟩, _⟩ := h
    exact ⟨⟨p, slide_symm s⟩, fun i hi => (tick_inj (e i)).trans hi⟩

end anybox

/-! ### The pieces -/

/-- The plates that are shown. There are `k` single-use plates. There are `k + 1` rows. Each row has
one plate for every position and one more plate that says that the row is idle. -/
inductive Piece (n k : Nat)
  | part (i : Fin k)
  | idle (l : Fin (k + 1))
  | cell (l : Fin (k + 1)) (u : Fin (n + 3))

/-- Exactly the first `l` single-use plates are in. -/
def At (s : Piece n k → Bool) (l : Fin (k + 1)) : Prop :=
  ∀ i, s (.part i) = true ↔ i.val < l.val

/-- The same position, or a move that can be reversed. -/
def Tied (Z : Motion.Puzzle P) (p q : P) : Prop := p = q ∨ (Z.move p q ∧ Z.move q p)

/-- A move that can't be reversed. -/
def Falls (Z : Motion.Puzzle P) (p q : P) : Prop := Z.move p q ∧ ¬ Z.move q p

/-- What the rods allow. The single-use plates go in one after the other. Two plates of one row are
on together only if their positions are tied. Neighbouring rows allow the one-way moves. In row `l`
only positions are used from which the rest of the single-use plates is enough. An idle row is not
the row that counts. -/
structure Good (Z : Motion.Puzzle P) (name : Fin (n + 3) → P) (s : Piece n k → Bool) : Prop where
  level : ∃ l, At s l
  tied : ∀ l u v, s (.cell l u) = true → s (.cell l v) = true →
    Tied Z (name u) (name v) ∧ Room Z (name u) (k - l.val)
  next : ∀ (i : Fin k) u v, s (.cell i.castSucc u) = true → s (.cell i.succ v) = true →
    Falls Z (name u) (name v)
  idle : ∀ l, s (.idle l) = true → ¬ At s l
  some : ∀ l, s (.idle l) = true ∨ ∃ u, s (.cell l u) = true

theorem At.one {s : Piece n k → Bool} {l m : Fin (k + 1)} (h : At s l) (h' : At s m) : l = m := by
  refine Fin.ext (Classical.byContradiction fun ne => ?_)
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · have := (h ⟨l.val, by omega⟩).1 ((h' ⟨l.val, by omega⟩).2 lt)
    exact absurd this (Nat.lt_irrefl _)
  · have := (h' ⟨m.val, by omega⟩).1 ((h ⟨m.val, by omega⟩).2 lt)
    exact absurd this (Nat.lt_irrefl _)

open Classical in
/-- The row that counts. -/
noncomputable def row (s : Piece n k → Bool) : Fin (k + 1) :=
  if h : ∃ l, At s l then choose h else 0

theorem At.row {s : Piece n k → Bool} {l : Fin (k + 1)} (h : At s l) : row s = l := by
  have e : ∃ l, At s l := ⟨l, h⟩
  unfold SingleUseBox.row
  rw [dif_pos e]
  exact (Classical.choose_spec e).one h

/-- The position that the plates show. It is the first plate that is on in the row that counts. -/
noncomputable def shows (name : Fin (n + 3) → P) (s : Piece n k → Bool) : P :=
  name (first fun u => s (.cell (row s) u))

section play

variable {Z : Motion.Puzzle P} {name : Fin (n + 3) → P} {s t : Piece n k → Bool}

theorem Good.on (h : Good Z name s) {l : Fin (k + 1)} (a : At s l) :
    s (.cell l (first fun u => s (.cell l u))) = true :=
  first_on ((h.some l).resolve_left fun i => h.idle l i a)

/-- The number of single-use plates that are in. -/
noncomputable def inside (s : Piece n k → Bool) : Nat := (row s).val

/-- What a single move does. Either all single-use plates stay, and then the position stays or moves
along a move that can be reversed. Or one of them goes in, and this is a one-way move. -/
theorem good_step (hs : Good Z name s) (ht : Good Z name t) (move : OneMove s t)
    (once : Once Piece.part s t) :
    (inside t = inside s ∧ Tied Z (shows name s) (shows name t)) ∨
      (inside t = inside s + 1 ∧ Falls Z (shows name s) (shows name t)) := by
  obtain ⟨l, hl⟩ := hs.level
  obtain ⟨m, hm⟩ := ht.level
  have us := hs.on hl
  have ut := ht.on hm
  unfold inside shows
  rw [hl.row, hm.row]
  obtain ⟨i, ne, same⟩ := move
  by_cases c : ∃ j, i = .part j
  · obtain ⟨j, rfl⟩ := c
    right
    have sj : s (.part j) = false := by
      cases e : s (.part j) with
      | false => rfl
      | true => exact absurd ((once j e).trans e.symm) ne
    have tj : t (.part j) = true := by
      cases e : t (.part j) with
      | true => rfl
      | false => exact absurd (e.trans sj.symm) ne
    have low : ¬ j.val < l.val := fun h => by rw [(hl j).2 h] at sj; exact absurd sj (by simp)
    have high : j.val < m.val := (hm j).1 tj
    have other : ∀ x : Fin k, x ≠ j → (x.val < l.val ↔ x.val < m.val) := fun x hx => by
      rw [← hl x, ← hm x, same (.part x) fun e => hx (Piece.part.inj e)]
    have el : l.val = j.val := Classical.byContradiction fun h => by
      have := (other ⟨l.val, by omega⟩ fun e => h (congrArg Fin.val e)).2 (by simp only; omega)
      exact absurd this (Nat.lt_irrefl _)
    have em : m.val = j.val + 1 := Classical.byContradiction fun h => by
      have := (other ⟨j.val + 1, by omega⟩ fun e => absurd (congrArg Fin.val e) (by simp)).2
        (by simp only; omega)
      simp only at this
      omega
    refine ⟨by omega, ?_⟩
    have l' : l = j.castSucc := Fin.ext el
    have m' : m = j.succ := Fin.ext em
    rw [same _ (by simp)] at ut
    subst l' m'
    exact hs.next j _ _ us ut
  · left
    have parts : ∀ j, t (.part j) = s (.part j) := fun j => same _ fun e => c ⟨j, e.symm⟩
    have e : m = l := by
      refine hm.one fun j => ?_
      rw [parts j]
      exact hl j
    subst e
    refine ⟨rfl, ?_⟩
    cases e : s i with
    | false =>
      refine (ht.tied m _ _ ?_ ut).1
      by_cases h : Piece.cell m (first fun u => s (.cell m u)) = i
      · rw [h, e] at us
        exact absurd us (by simp)
      · rw [same _ h]; exact us
    | true =>
      refine (hs.tied m _ _ us ?_).1
      by_cases h : Piece.cell m (first fun u => t (.cell m u)) = i
      · rw [h]; exact e
      · rw [← same _ h]; exact ut

end play


/-! ### Every move can be made -/

open Classical in
/-- If all mixtures of two states are good and look the same, one leads to the other. -/
theorem morph {I : Type} {law : (I → Bool) → (I → Bool) → Prop} {R : (I → Bool) → Prop}
    {read : (I → Bool) → P} {s t : I → Bool} {p : P} (all : List I) (every : ∀ i, i ∈ all)
    (good : ∀ x, (∀ i, x i = s i ∨ x i = t i) → R x ∧ read x = p)
    (ok : ∀ x y, (∀ i, x i = s i ∨ x i = t i) → (∀ i, y i = s i ∨ y i = t i) → law x y) :
    Run (Moves law R) read s 0 t := by
  have mix : ∀ (l : List I) i, (if i ∈ l then t i else s i) = s i ∨
      (if i ∈ l then t i else s i) = t i := fun l i => by
    by_cases h : i ∈ l
    · exact .inr (if_pos h)
    · exact .inl (if_neg h)
  have go : ∀ l : List I, Run (Moves law R) read s 0 fun i => if i ∈ l then t i else s i := by
    intro l
    induction l with
    | nil =>
      have e : (fun i => if i ∈ ([] : List I) then t i else s i) = s := by
        funext i
        exact if_neg (List.not_mem_nil i)
      rw [e]
      exact .stay
    | cons j l ih =>
      have other : ∀ i, i ≠ j → (if i ∈ j :: l then t i else s i) = if i ∈ l then t i else s i := by
        intro i hi
        by_cases h : i ∈ l
        · rw [if_pos h, if_pos (List.mem_cons_of_mem _ h)]
        · rw [if_neg h, if_neg fun h' => (List.mem_cons.1 h').elim hi h]
      by_cases e : (if j ∈ j :: l then t j else s j) = if j ∈ l then t j else s j
      · have e' : (fun i => if i ∈ j :: l then t i else s i) =
            fun i => if i ∈ l then t i else s i := by
          funext i
          by_cases h : i = j
          · rw [h]; exact e
          · exact other i h
        rw [e']
        exact ih
      · exact .still ih ⟨(good _ (mix l)).1, (good _ (mix (j :: l))).1, ⟨j, e, other⟩,
          ok _ _ (mix l) (mix (j :: l))⟩ ((good _ (mix (j :: l))).2.trans (good _ (mix l)).2.symm)
  have e : (fun i => if i ∈ all then t i else s i) = t := funext fun i => if_pos (every i)
  have r := go all
  rwa [e] at r

/-- The first plate that is on stays the first one when later ones are turned off. -/
theorem first_less {f g : Fin (n + 3) → Bool} (less : ∀ u, g u = true → f u = true)
    (on : g (first f) = true) (some : ∃ u, f u = true) : first g = first f := by
  have find : ∀ l : List (Fin (n + 3)), ∀ u, l.find? f = .some u → g u = true →
      l.find? g = .some u := by
    intro l u
    induction l with
    | nil => intro h _; exact h
    | cons v l ih =>
      intro h hu
      cases e : f v with
      | true =>
        rw [List.find?_cons_of_pos _ e] at h
        cases h
        exact List.find?_cons_of_pos _ hu
      | false =>
        have e' : ¬ g v = true := fun h => by rw [less v h] at e; exact absurd e (by simp)
        rw [List.find?_cons_of_neg _ (by rw [e]; simp)] at h
        rw [List.find?_cons_of_neg _ e']
        exact ih h hu
  obtain ⟨u, hu⟩ := some
  cases e : (fins (n + 3)).find? f with
  | none => exact absurd hu (List.find?_eq_none.1 e u (fins_complete _ u))
  | some v =>
    have fv : first f = v := by unfold first; rw [e]; rfl
    rw [fv] at on ⊢
    unfold first
    rw [find _ v e on]
    rfl

instance {A B : Type} [Listed A] [Listed B] : Listed (A × B) :=
  ⟨(Listed.all : List A).bind fun a => (Listed.all : List B).map fun b => (a, b), fun (a, b) =>
    List.mem_bind.2 ⟨a, Listed.complete a, List.mem_map.2 ⟨b, Listed.complete b, rfl⟩⟩⟩

theorem size_prod {A B : Type} [Listed A] [Listed B] : size (A × B) = size A * size B := by
  have go : ∀ l : List A, (l.bind fun a => (Listed.all : List B).map fun b => (a, b)).length =
      l.length * size B := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.bind_cons, List.length_append, ih, List.length_map, List.length_cons, Nat.succ_mul,
        Nat.add_comm]
      rfl
  exact go _

instance : Listed (Piece n k) :=
  ⟨(fins k).map .part ++ ((fins (k + 1)).map .idle ++
    (Listed.all : List (Fin (k + 1) × Fin (n + 3))).map fun x => .cell x.1 x.2), by
    intro x
    cases x with
    | part i => exact List.mem_append.2 (.inl (List.mem_map.2 ⟨i, fins_complete _ i, rfl⟩))
    | idle l =>
      exact List.mem_append.2 (.inr (List.mem_append.2 (.inl
        (List.mem_map.2 ⟨l, fins_complete _ l, rfl⟩))))
    | cell l u =>
      exact List.mem_append.2 (.inr (List.mem_append.2 (.inr
        (List.mem_map.2 ⟨(l, u), Listed.complete _, rfl⟩))))⟩

open Classical in
/-- A state put together from its parts. -/
noncomputable def build (l : Nat) (idle : Fin (k + 1) → Prop)
    (on : Fin (k + 1) → Fin (n + 3) → Prop) : Piece n k → Bool
  | .part i => decide (i.val < l)
  | .idle m => decide (idle m)
  | .cell m u => decide (on m u)

section build

variable {l : Fin (k + 1)} {idle : Fin (k + 1) → Prop} {on : Fin (k + 1) → Fin (n + 3) → Prop}
  {Z : Motion.Puzzle P} {name : Fin (n + 3) → P} {s t : Piece n k → Bool}

theorem build_at : At (build (n := n) l.val idle on) l := fun _ => decide_eq_true_iff _

theorem build_cell {m u} : build (k := k) l.val idle on (.cell m u) = true ↔ on m u := by
  simp [build]

theorem build_idle {m} : build (k := k) l.val idle on (.idle m) = true ↔ idle m := by
  simp [build]

theorem build_good
    (tied : ∀ m u v, on m u → on m v → Tied Z (name u) (name v) ∧ Room Z (name u) (k - m.val))
    (next : ∀ (i : Fin k) u v, on i.castSucc u → on i.succ v → Falls Z (name u) (name v))
    (off : ¬ idle l) (some : ∀ m, idle m ∨ ∃ u, on m u) :
    Good Z name (build l.val idle on) where
  level := ⟨l, build_at⟩
  tied m u v a b := tied m u v (build_cell.1 a) (build_cell.1 b)
  next i u v a b := next i u v (build_cell.1 a) (build_cell.1 b)
  idle _ a h := off (h.one build_at ▸ build_idle.1 a)
  some x := (some x).imp build_idle.2 fun ⟨u, h⟩ => ⟨u, build_cell.2 h⟩

/-- The position shown belongs to a plate that is on. -/
theorem build_shows (some : ∃ u, on l u) :
    ∃ u, on l u ∧ shows name (build l.val idle on) = name u := by
  obtain ⟨u, hu⟩ := some
  have h := first_on (f := fun u => build l.val idle on (.cell l u)) ⟨u, build_cell.2 hu⟩
  exact ⟨_, build_cell.1 h, by unfold shows; rw [build_at.row]⟩

/-- Only the plate of the position `u` in row `l` is on, and all other rows are idle. -/
noncomputable def calm (l : Fin (k + 1)) (u : Fin (n + 3)) : Piece n k → Bool :=
  build l.val (fun m => m ≠ l) fun m w => m = l ∧ w = u

theorem calm_good {u : Fin (n + 3)} (room : Room Z (name u) (k - l.val)) :
    Good Z name (calm l u) := by
  refine build_good ?_ ?_ (fun h => h rfl) fun m => ?_
  · rintro m v w ⟨rfl, rfl⟩ ⟨_, rfl⟩
    exact ⟨.inl rfl, room⟩
  · rintro i v w ⟨a, _⟩ ⟨b, _⟩
    have := congrArg Fin.val (a.trans b.symm)
    simp at this
  · by_cases h : m = l
    · exact .inr ⟨u, h, rfl⟩
    · exact .inl h

theorem calm_shows {u : Fin (n + 3)} : shows name (calm l u) = name u := by
  obtain ⟨v, ⟨_, e⟩, h⟩ := build_shows (name := name) (l := l) (idle := fun m => m ≠ l)
    (on := fun m w => m = l ∧ w = u) ⟨u, rfl, rfl⟩
  rw [e] at h
  exact h

/-- Every state can be tidied up without a change of the position. -/
theorem settle (h : Good Z name s) : ∃ l u, Room Z (name u) (k - l.val) ∧
    shows name s = name u ∧
    Run (Moves (Once Piece.part) (Good Z name)) (shows name) s 0 (calm l u) := by
  obtain ⟨l, hl⟩ := h.level
  have on := h.on hl
  have idle : s (.idle l) = false := by
    cases e : s (.idle l) with
    | false => rfl
    | true => exact absurd hl (h.idle l e)
  refine ⟨l, first fun u => s (.cell l u), (h.tied l _ _ on on).2, by
    unfold shows; rw [hl.row], ?_⟩
  -- First all other rows become idle.
  let t : Piece n k → Bool := fun
    | .part i => s (.part i)
    | .idle m => if m = l then false else true
    | .cell m u => s (.cell m u)
  have same : ∀ {x y : Piece n k → Bool}, (∀ i, x (.part i) = s (.part i)) →
      Once Piece.part x y ∨ ¬ ∀ i, y (.part i) = s (.part i) := fun {x y} a => by
    by_cases b : ∀ i, y (.part i) = s (.part i)
    · exact .inl fun i hi => by rw [b i, ← a i]; exact hi
    · exact .inr b
  have one : Run (Moves (Once Piece.part) (Good Z name)) (shows name) s 0 t := by
    have parts : ∀ {x : Piece n k → Bool}, (∀ i, x i = s i ∨ x i = t i) →
        ∀ i, x (.part i) = s (.part i) := fun hx i => (hx (.part i)).elim id id
    refine morph (p := shows name s) Listed.all Listed.complete (fun x hx => ?_)
      fun x y hx hy => (same (parts hx)).resolve_right fun c => c (parts hy)
    have cells : ∀ m u, x (.cell m u) = s (.cell m u) := fun m u => (hx (.cell m u)).elim id id
    have xl : At x l := fun i => by rw [parts hx i]; exact hl i
    refine ⟨⟨⟨l, xl⟩, fun m u v a b => h.tied m u v (cells m u ▸ a) (cells m v ▸ b),
      fun i u v a b => h.next i u v (cells _ u ▸ a) (cells _ v ▸ b), fun m a b => ?_,
      fun m => ?_⟩, ?_⟩
    · have e := b.one xl
      subst e
      rcases hx (.idle m) with c | c
      · rw [c, idle] at a; exact absurd a (by simp)
      · rw [c] at a; simp [t] at a
    · by_cases e : m = l
      · exact .inr ⟨_, by rw [cells, e]; exact on⟩
      · rcases hx (.idle m) with c | c
        · rcases h.some m with d | ⟨u, d⟩
          · exact .inl (c.trans d)
          · exact .inr ⟨u, (cells m u).trans d⟩
        · exact .inl (by rw [c]; simp [t, e])
    · unfold shows
      rw [xl.row, hl.row]
      simp only [cells]
  -- Then all plates but one are turned off.
  refine one.then (morph (p := shows name s) Listed.all Listed.complete (fun x hx => ?_)
    fun x y hx hy => ?_)
  all_goals
    have parts : ∀ {x : Piece n k → Bool}, (∀ i, x i = t i ∨ x i = calm l _ i) →
        ∀ i, x (.part i) = s (.part i) := fun hx i => (hx (.part i)).elim id fun e => by
      have : (calm l (first fun u => s (.cell l u)) (.part i) = true) ↔ s (.part i) = true :=
        (decide_eq_true_iff _).trans (hl i).symm
      rw [e]
      exact Bool.eq_iff_iff.2 this
  · have less : ∀ m u, x (.cell m u) = true → s (.cell m u) = true := fun m u a => by
      rcases hx (.cell m u) with e | e
      · exact e.symm.trans a
      · rw [e] at a
        obtain ⟨rfl, rfl⟩ := build_cell.1 a
        exact on
    have keep : x (.cell l (first fun u => s (.cell l u))) = true := by
      rcases hx (.cell l (first fun u => s (.cell l u))) with e | e
      · exact e.trans on
      · exact e.trans (build_cell.2 ⟨rfl, rfl⟩)
    have idles : ∀ m, x (.idle m) = decide (m ≠ l) := fun m => by
      rcases hx (.idle m) with e | e
      · rw [e]; by_cases c : m = l <;> simp [t, c]
      · rw [e]; by_cases c : m = l <;> simp [calm, build, c]
    have xl : At x l := fun i => by rw [parts hx i]; exact hl i
    refine ⟨⟨⟨l, xl⟩, fun m u v a b => h.tied m u v (less _ _ a) (less _ _ b),
      fun i u v a b => h.next i u v (less _ _ a) (less _ _ b), fun m a b => ?_, fun m => ?_⟩, ?_⟩
    · rw [idles] at a
      exact of_decide_eq_true a (b.one xl)
    · by_cases e : m = l
      · exact .inr ⟨_, by rw [e]; exact keep⟩
      · exact .inl ((idles m).trans (decide_eq_true e))
    · unfold shows
      rw [xl.row, hl.row]
      exact congrArg name (first_less (less l) keep ⟨_, on⟩)
  · exact (same (parts hx)).resolve_right fun c => c (parts hy)

/-- One more plate changes, and the position stays. -/
theorem Run.step {law : (Piece n k → Bool) → (Piece n k → Bool) → Prop}
    {R : (Piece n k → Bool) → Prop} {read : (Piece n k → Bool) → P} {a b : Piece n k → Bool}
    (h : Moves law R a b) :
    (read b = read a → Run (Moves law R) read a 0 b) ∧
      (read b ≠ read a → Run (Moves law R) read a 1 b) :=
  ⟨Run.one h, fun e => .turn .stay h e⟩

/-- From every state every move of the puzzle can be made. -/
theorem good_go (onto : ∀ p, ∃ u, name u = p) (h : Good Z name s) {q : P}
    (m : Z.move (shows name s) q) : ∃ t, Good Z name t ∧ shows name t = q ∧
      Run (Moves (Once Piece.part) (Good Z name)) (shows name) s 1 t := by
  obtain ⟨l, u, room, e, run⟩ := settle h
  obtain ⟨v, rfl⟩ := onto q
  rw [e] at m
  have ne : name v ≠ name u := fun e => Z.changes _ (e ▸ m)
  have uv : v ≠ u := fun e => ne (e ▸ rfl)
  by_cases back : Z.move (name v) (name u)
  · have room' : Room Z (name v) (k - l.val) := room.both m back
    let duo : Piece n k → Bool := build l.val (fun m => m ≠ l) fun m w => m = l ∧ (w = u ∨ w = v)
    have good : Good Z name duo := by
      refine build_good ?_ ?_ (fun h => h rfl) fun m => ?_
      · rintro m w x ⟨rfl, a⟩ ⟨_, b⟩
        rcases a with rfl | rfl <;> rcases b with rfl | rfl
        · exact ⟨.inl rfl, room⟩
        · exact ⟨.inr ⟨m, back⟩, room⟩
        · exact ⟨.inr ⟨back, m⟩, room'⟩
        · exact ⟨.inl rfl, room'⟩
      · rintro i w x ⟨a, _⟩ ⟨b, _⟩
        have := congrArg Fin.val (a.trans b.symm)
        simp at this
      · by_cases h : m = l
        · exact .inr ⟨u, h, .inl rfl⟩
        · exact .inl h
    have a : Moves (Once Piece.part) (Good Z name) (calm l u) duo := by
      refine ⟨calm_good room, good, ⟨.cell l v, ?_, fun j hj => ?_⟩, fun i h => h⟩
      · simp [calm, duo, build, uv]
      · cases j with
        | part i => rfl
        | idle i => rfl
        | cell m w =>
          have : ¬ (m = l ∧ w = v) := fun ⟨a, b⟩ => hj (by rw [a, b])
          refine Bool.eq_iff_iff.2 (build_cell.trans (Iff.trans ?_ build_cell.symm))
          exact ⟨fun ⟨a, b⟩ => ⟨a, b.resolve_right fun b => this ⟨a, b⟩⟩, fun ⟨a, b⟩ => ⟨a, .inl b⟩⟩
    have b : Moves (Once Piece.part) (Good Z name) duo (calm l v) := by
      refine ⟨good, calm_good room', ⟨.cell l u, ?_, fun j hj => ?_⟩, fun i h => h⟩
      · simp [calm, duo, build, uv.symm]
      · cases j with
        | part i => rfl
        | idle i => rfl
        | cell m w =>
          have : ¬ (m = l ∧ w = u) := fun ⟨a, b⟩ => hj (by rw [a, b])
          refine Bool.eq_iff_iff.2 (build_cell.trans (Iff.trans ?_ build_cell.symm))
          exact ⟨fun ⟨a, b⟩ => ⟨a, .inr b⟩, fun ⟨a, b⟩ => ⟨a, b.resolve_left fun b => this ⟨a, b⟩⟩⟩
    refine ⟨calm l v, calm_good room', calm_shows, ?_⟩
    have cu : shows name (calm l u) = name u := calm_shows
    have cv : shows name (calm l v) = name v := calm_shows
    obtain ⟨w, ⟨_, hw⟩, hs⟩ := build_shows (name := name) (l := l) (idle := fun m => m ≠ l)
      (on := fun m w => m = l ∧ (w = u ∨ w = v)) ⟨u, rfl, .inl rfl⟩
    have hs : shows name duo = name w := hs
    rcases hw with rfl | rfl
    · have r := (run.trans ((Run.step a).1 (hs.trans cu.symm))).trans
        ((Run.step b).2 (by rw [cv, hs]; exact ne))
      exact r
    · have r := (run.trans ((Run.step a).2 (by rw [hs, cu]; exact ne))).trans
        ((Run.step b).1 (cv.trans hs.symm))
      exact r
  · obtain ⟨lt, room'⟩ := room.once m back
    let i : Fin k := ⟨l.val, lt⟩
    have hl : i.castSucc = l := Fin.ext rfl
    have differ : i.succ ≠ l := fun e => by
      have := congrArg Fin.val e
      simp [i] at this
    let on : Fin (k + 1) → Fin (n + 3) → Prop := fun m w => (m = l ∧ w = u) ∨ (m = i.succ ∧ w = v)
    have tied : ∀ m w x, on m w → on m x →
        Tied Z (name w) (name x) ∧ Room Z (name w) (k - m.val) := by
      rintro m w x (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨.inl rfl, room⟩
      · exact absurd a.symm differ
      · exact absurd a differ
      · exact ⟨.inl rfl, room'⟩
    have next : ∀ (j : Fin k) w x, on j.castSucc w → on j.succ x → Falls Z (name w) (name x) := by
      rintro j w x (⟨a, rfl⟩ | ⟨a, rfl⟩) (⟨b, rfl⟩ | ⟨b, rfl⟩)
      · have := congrArg Fin.val (a.trans b.symm)
        simp at this
      · exact ⟨m, back⟩
      · have a := congrArg Fin.val a
        have b := congrArg Fin.val b
        simp [i] at a b
        omega
      · have := congrArg Fin.val (a.trans b.symm)
        simp at this
    let x : Piece n k → Bool := build l.val (fun m => m ≠ l) on
    let y : Piece n k → Bool := build l.val (fun m => m ≠ l ∧ m ≠ i.succ) on
    let z : Piece n k → Bool := build i.succ.val (fun m => m ≠ l ∧ m ≠ i.succ) on
    have full : ∀ m, (m ≠ l ∧ m ≠ i.succ) ∨ ∃ w, on m w := fun m => by
      by_cases a : m = l
      · exact .inr ⟨u, .inl ⟨a, rfl⟩⟩
      · by_cases b : m = i.succ
        · exact .inr ⟨v, .inr ⟨b, rfl⟩⟩
        · exact .inl ⟨a, b⟩
    have gx : Good Z name x := build_good tied next (fun h => h rfl) fun m =>
      (full m).imp And.left id
    have gy : Good Z name y := build_good tied next (fun h => h.1 rfl) full
    have gz : Good Z name z := build_good tied next (fun h => h.2 rfl) full
    have shown : ∀ idle, shows name (build l.val idle on) = name u := fun idle => by
      obtain ⟨w, hw, hs⟩ := build_shows (name := name) (l := l) (idle := idle) (on := on)
        ⟨u, .inl ⟨rfl, rfl⟩⟩
      rcases hw with ⟨_, rfl⟩ | ⟨a, _⟩
      · exact hs
      · exact absurd a.symm differ
    have sz : shows name z = name v := by
      obtain ⟨w, hw, hs⟩ := build_shows (name := name) (l := i.succ)
        (idle := fun m => m ≠ l ∧ m ≠ i.succ) (on := on) ⟨v, .inr ⟨rfl, rfl⟩⟩
      rcases hw with ⟨a, _⟩ | ⟨_, rfl⟩
      · exact absurd a differ
      · exact hs
    have a : Moves (Once Piece.part) (Good Z name) (calm l u) x := by
      refine ⟨calm_good room, gx, ⟨.cell i.succ v, ?_, fun j hj => ?_⟩, fun i h => h⟩
      · simp [calm, x, build, on, differ]
      · cases j with
        | part i => rfl
        | idle i => rfl
        | cell m w =>
          have : ¬ (m = i.succ ∧ w = v) := fun ⟨a, b⟩ => hj (by rw [a, b])
          refine Bool.eq_iff_iff.2 (build_cell.trans (Iff.trans ?_ build_cell.symm))
          exact ⟨fun a => a.resolve_right this, .inl⟩
    have b : Moves (Once Piece.part) (Good Z name) x y := by
      refine ⟨gx, gy, ⟨.idle i.succ, ?_, fun j hj => ?_⟩, fun i h => h⟩
      · simp [x, y, build, differ]
      · cases j with
        | part i => rfl
        | cell m w => rfl
        | idle m =>
          have : m ≠ i.succ := fun e => hj (by rw [e])
          simp [x, y, build, this]
    have c : Moves (Once Piece.part) (Good Z name) y z := by
      refine ⟨gy, gz, ⟨.part i, ?_, fun j hj => ?_⟩, fun j h => ?_⟩
      · simp [y, z, build, i]
      · cases j with
        | idle m => rfl
        | cell m w => rfl
        | part j =>
          have : j.val ≠ l.val := fun e => hj (congrArg Piece.part (Fin.ext e))
          refine Bool.eq_iff_iff.2 ((decide_eq_true_iff _).trans
            (Iff.trans ?_ (decide_eq_true_iff _).symm))
          show j.val < l.val + 1 ↔ j.val < l.val
          omega
      · have h : j.val < l.val := of_decide_eq_true h
        refine decide_eq_true ?_
        show j.val < l.val + 1
        omega
    have cu : shows name (calm l u) = name u := calm_shows
    have sx : shows name x = name u := shown _
    have sy : shows name y = name u := shown _
    refine ⟨z, gz, sz, ?_⟩
    exact ((run.trans ((Run.step a).1 (sx.trans cu.symm))).trans
      ((Run.step b).1 (sy.trans sx.symm))).trans ((Run.step c).2 (by rw [sz, sy]; exact ne))

/-- Every solution can be played. -/
theorem good_route (onto : ∀ p, ∃ u, name u = p) (h : Good Z name s) {j : Nat} {q : P}
    (r : Z.Route (shows name s) j q) : ∃ t, Good Z name t ∧ shows name t = q ∧
      Run (Moves (Once Piece.part) (Good Z name)) (shows name) s j t := by
  induction r with
  | stay => exact ⟨s, h, rfl, .stay⟩
  | move _ m ih =>
    obtain ⟨t, ht, e, run⟩ := ih
    rw [← e] at m
    obtain ⟨t', ht', e', run'⟩ := good_go onto ht m
    exact ⟨t', ht', e', run.trans run'⟩

/-- Every play is a solution. -/
theorem good_run {j : Nat}
    (r : Run (Moves (Once Piece.part) (Good Z name)) (shows name) s j t) :
    Z.Route (shows name s) j (shows name t) := by
  induction r with
  | stay => exact .stay
  | still _ _ e ih => rw [e]; exact ih
  | turn _ h e ih =>
    refine .move ih ?_
    rcases good_step h.1 h.2.1 h.2.2.1 h.2.2.2 with ⟨_, a⟩ | ⟨_, a⟩
    · exact (a.resolve_left fun x => e x.symm).1
    · exact a.1

end build

/-! ### Short rules -/

/-- The hidden helper plates, one list for every row. -/
abbrev Help (n k : Nat) := Fin (k + 1) × Fin (n + 1)

/-- All plates. -/
abbrev Plate (n k : Nat) := Piece n k ⊕ Help n k

open Classical in
/-- If `b` fails, the two plates are not on together. If `b` holds, the rule says nothing. -/
noncomputable def ban {I : Type} (b : Prop) (x y : I) : Rule I :=
  if b then [(x, true), (x, false)] else [(x, false), (y, false)]

theorem ban_holds {I : Type} {b : Prop} {x y : I} {s : I → Bool} :
    Holds (ban b x y) s ↔ (s x = true → s y = true → b) := by
  unfold ban
  by_cases h : b
  · rw [if_pos h]
    refine ⟨fun _ _ _ => h, fun _ => ?_⟩
    cases e : s x with
    | true => exact ⟨(x, true), by simp, e⟩
    | false => exact ⟨(x, false), by simp, e⟩
  · rw [if_neg h]
    constructor
    · rintro ⟨l, hl, e⟩ a b'
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl
      · have e : s x = false := e
        rw [a] at e; exact absurd e (by simp)
      · have e : s y = false := e
        rw [b'] at e; exact absurd e (by simp)
    · intro a
      cases ex : s x with
      | false => exact ⟨(x, false), by simp, ex⟩
      | true =>
        cases ey : s y with
        | false => exact ⟨(y, false), by simp, ey⟩
        | true => exact absurd (a ex ey) h

/-- The plates of a row, the idle plate first. -/
def full (l : Fin (k + 1)) (u : Fin (n + 1 + 3)) : Piece n k :=
  if h : u.val = 0 then .idle l else .cell l ⟨u.val - 1, by omega⟩

theorem full_on {s : Piece n k → Bool} {l : Fin (k + 1)} : (∃ u, s (full l u) = true) ↔
    s (.idle l) = true ∨ ∃ u, s (.cell l u) = true := by
  constructor
  · intro ⟨u, h⟩
    unfold full at h
    by_cases c : u.val = 0
    · rw [dif_pos c] at h; exact .inl h
    · rw [dif_neg c] at h; exact .inr ⟨_, h⟩
  · rintro (h | ⟨u, h⟩)
    · exact ⟨⟨0, by omega⟩, h⟩
    · refine ⟨⟨u.val + 1, by omega⟩, ?_⟩
      unfold full
      rw [dif_neg (by simp)]
      exact h

theorem full_inj {l : Fin (k + 1)} {u v : Fin (n + 1 + 3)}
    (h : full (k := k) l u = full l v) : u = v := by
  unfold full at h
  by_cases a : u.val = 0 <;> by_cases b : v.val = 0
  · exact Fin.ext (a.trans b.symm)
  · rw [dif_pos a, dif_neg b] at h; exact absurd h (by simp)
  · rw [dif_neg a, dif_pos b] at h; exact absurd h (by simp)
  · rw [dif_neg a, dif_neg b] at h
    have := congrArg Fin.val (Piece.cell.inj h).2
    simp only at this
    exact Fin.ext (by omega)

/-- The number of a rule. -/
abbrev Name (n k : Nat) := Fin k ⊕ ((Fin (k + 1) × (Fin (n + 3) × Fin (n + 3))) ⊕
  ((Fin k × (Fin (n + 3) × Fin (n + 3))) ⊕ (Fin (k + 1) ⊕ (Fin (k + 1) × Fin (n + 1 + 1)))))

/-- The rules, three plates at most in each. -/
noncomputable def rule (Z : Motion.Puzzle P) (name : Fin (n + 3) → P) : Name n k → Rule (Plate n k)
  -- The single-use plates go in one after the other.
  | .inl i => if h : 0 < i.val then
      [(.inl (.part i), false), (.inl (.part ⟨i.val - 1, by omega⟩), true)]
    else [(.inl (.part i), false), (.inl (.part i), true)]
  | .inr (.inl (l, u, v)) => ban (Tied Z (name u) (name v) ∧ Room Z (name u) (k - l.val))
      (.inl (.cell l u)) (.inl (.cell l v))
  | .inr (.inr (.inl (i, u, v))) => ban (Falls Z (name u) (name v))
      (.inl (.cell i.castSucc u)) (.inl (.cell i.succ v))
  -- An idle row is not the row that counts.
  | .inr (.inr (.inr (.inl l))) => [(.inl (.idle l), false),
      (if h : 0 < l.val then (.inl (.part ⟨l.val - 1, by omega⟩), false)
        else (.inl (.idle l), false)),
      (if h : l.val < k then (.inl (.part ⟨l.val, h⟩), true) else (.inl (.idle l), false))]
  | .inr (.inr (.inr (.inr (l, i)))) =>
      chain (fun u => .inl (full l u)) (fun i => .inr (l, i)) i

/-- All rules. -/
noncomputable def ruleList (Z : Motion.Puzzle P) (name : Fin (n + 3) → P) :
    List (Rule (Plate n k)) :=
  (Listed.all : List (Name n k)).map (rule Z name)

theorem rule_small (Z : Motion.Puzzle P) (name : Fin (n + 3) → P) :
    ∀ c, c ∈ ruleList (k := k) Z name → c.length ≤ 3 := by
  intro c hc
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hc
  have short : ∀ (b : Prop) (x y : Plate n k), (ban b x y).length ≤ 3 := fun b x y => by
    unfold ban; split <;> simp
  rcases j with i | ⟨l, u, v⟩ | ⟨i, u, v⟩ | l | ⟨l, i⟩
  · show (dite _ _ _ : Rule _).length ≤ 3
    split <;> simp
  · exact short _ _ _
  · exact short _ _ _
  · exact Nat.le_refl 3
  · exact Nat.le_refl 3

section rules

variable {Z : Motion.Puzzle P} {name : Fin (n + 3) → P} {s t : Piece n k → Bool}
  {h g : Help n k → Bool}

/-- If every plate that is in has its neighbour in, the plates are in up to some number. -/
theorem level_of : ∀ {k : Nat} (f : Fin k → Bool),
    (∀ i : Fin k, ∀ _ : 0 < i.val, f i = true → f ⟨i.val - 1, by omega⟩ = true) →
    ∃ l : Fin (k + 1), ∀ i, f i = true ↔ i.val < l.val
  | 0, _, _ => ⟨0, fun i => i.elim0⟩
  | k + 1, f, down => by
    obtain ⟨l, hl⟩ := level_of (fun i : Fin k => f i.castSucc) fun i h e => down i.castSucc h e
    by_cases e : l.val = k ∧ f (Fin.last k) = true
    · refine ⟨⟨k + 1, by omega⟩, fun i => ⟨fun _ => i.isLt, fun _ => ?_⟩⟩
      by_cases c : i.val < k
      · exact (hl ⟨i.val, c⟩).2 (by simp only; omega)
      · have : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [this]; exact e.2
    · refine ⟨⟨l.val, by omega⟩, fun i => ?_⟩
      by_cases c : i.val < k
      · exact hl ⟨i.val, c⟩
      · have : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
        subst this
        constructor
        · intro on
          refine absurd ⟨?_, on⟩ e
          by_cases pos : 0 < k
          · have := (hl ⟨k - 1, by omega⟩).1 (down (Fin.last k) pos on)
            simp only at this
            omega
          · omega
        · intro lt
          simp only [Fin.val_last] at lt
          omega

theorem written_iff : Written (ruleList Z name) s h ↔
    Good Z name s ∧ ∀ l, Links (fun u => s (full l u)) fun i => h (l, i) := by
  have on : ∀ {b : Bool}, b ≠ false ↔ b = true := by decide
  have all : Written (ruleList Z name) s h ↔ ∀ j, Holds (rule Z name j) (join s h) :=
    ⟨fun a j => a _ (List.mem_map.2 ⟨j, Listed.complete j, rfl⟩), fun a c hc => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hc
      exact a j⟩
  have order : ∀ i : Fin k, Holds (rule Z name (.inl i)) (join s h) ↔
      ∀ _ : 0 < i.val, s (.part i) = true → s (.part ⟨i.val - 1, by omega⟩) = true := by
    intro i
    show Holds (dite _ _ _) _ ↔ _
    by_cases c : 0 < i.val
    · rw [dif_pos c]
      constructor
      · rintro ⟨l, hl, e⟩ _ a
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
        rcases hl with rfl | rfl
        · have e : s (.part i) = false := e
          rw [a] at e; exact absurd e (by simp)
        · exact e
      · intro a
        cases e : s (.part i) with
        | false => exact ⟨_, List.mem_cons_self _ _, e⟩
        | true => exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self _ _), a c e⟩
    · rw [dif_neg c]
      refine ⟨fun _ c' => absurd c' c, fun _ => ?_⟩
      cases e : s (.part i) with
      | false => exact ⟨_, List.mem_cons_self _ _, e⟩
      | true => exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self _ _), e⟩
  have idle : ∀ {l m : Fin (k + 1)}, At s m →
      (Holds (rule Z name (.inr (.inr (.inr (.inl l))))) (join s h) ↔
        (s (.idle l) = true → l ≠ m)) := by
    intro l m hm
    show Holds [_, _, _] _ ↔ _
    rw [holds_if]
    constructor
    · intro a b e
      subst e
      by_cases c : l.val < k
      · rw [dif_pos c] at a
        have : s (.part ⟨l.val, c⟩) = true := a (on.2 b) (by
          by_cases d : 0 < l.val
          · rw [dif_pos d]; exact on.2 ((hm _).2 (by simp only; omega))
          · rw [dif_neg d]; exact on.2 b)
        exact absurd ((hm _).1 this) (Nat.lt_irrefl _)
      · rw [dif_neg c] at a
        have : s (.idle l) = false := a (on.2 b) (by
          by_cases d : 0 < l.val
          · rw [dif_pos d]; exact on.2 ((hm _).2 (by simp only; omega))
          · rw [dif_neg d]; exact on.2 b)
        rw [b] at this; exact absurd this (by simp)
    · intro a b c
      have b : s (.idle l) = true := on.1 b
      have ne : l.val ≠ m.val := fun e => a b (Fin.ext e)
      by_cases d : l.val < m.val
      · rw [dif_pos (by omega : l.val < k)]
        exact (hm _).2 d
      · rw [dif_pos (by omega : 0 < l.val)] at c
        have := (hm _).1 (on.1 c)
        simp only at this
        omega
  rw [all]
  constructor
  · intro a
    obtain ⟨m, hm⟩ := level_of (fun i => s (.part i)) fun i => (order i).1 (a (.inl i))
    have links : ∀ l, Links (fun u => s (full l u)) fun i => h (l, i) := fun l =>
      chain_links.1 fun i => a (.inr (.inr (.inr (.inr (l, i)))))
    exact ⟨⟨⟨m, hm⟩, fun l u v => (ban_holds (s := join s h)).1 (a (.inr (.inl (l, u, v)))),
      fun i u v => (ban_holds (s := join s h)).1 (a (.inr (.inr (.inl (i, u, v))))),
      fun l b c => (idle hm).1 (a (.inr (.inr (.inr (.inl l))))) b (At.one c hm),
      fun l => full_on.1 (links l).some⟩, links⟩
  · intro ⟨good, links⟩ j
    obtain ⟨m, hm⟩ := good.level
    rcases j with i | ⟨l, u, v⟩ | ⟨i, u, v⟩ | l | ⟨l, i⟩
    · refine (order i).2 fun c e => (hm _).2 ?_
      have := (hm i).1 e
      simp only
      omega
    · exact ban_holds.2 (good.tied l u v)
    · exact ban_holds.2 (good.next i u v)
    · exact (idle hm).2 fun b e => good.idle l b (e ▸ hm)
    · exact (chain_links (R := fun u => (.inl (full l u) : Plate n k))
        (M := fun i => .inr (l, i)) (s := join s h)).2 (links l) i

open Classical in
/-- The same position with other helpers is reached by moves of helpers alone. -/
theorem helpers_joined (a : Written (ruleList Z name) s h) (b : Written (ruleList Z name) s g) :
    Play (Written (ruleList Z name)) s h 0 s g := by
  obtain ⟨good, _⟩ := written_iff.1 a
  obtain ⟨_, bl⟩ := written_iff.1 b
  -- One row at a time.
  have one : ∀ (f : Help n k → Bool), (∀ l, Links (fun u => s (full l u)) fun i => f (l, i)) →
      ∀ l, Play (Written (ruleList Z name)) s f 0 s fun x => if x.1 = l then g x else f x := by
    intro f hf l
    obtain ⟨j, r⟩ := links_joined (hf l) (bl l)
    have fits : ∀ c, Links (fun u => s (full l u)) c →
        Written (ruleList Z name) s fun x => if x.1 = l then c x.2 else f x := fun c hc =>
      written_iff.2 ⟨good, fun m => by
        by_cases e : m = l
        · subst e; simp only [if_true]; exact hc
        · simp only [if_neg e]; exact hf m⟩
    have e1 : (fun x : Help n k => if x.1 = l then (fun i => f (l, i)) x.2 else f x) = f := by
      funext ⟨m, i⟩
      by_cases e : m = l
      · subst e; simp
      · simp [e]
    have e2 : (fun x : Help n k => if x.1 = l then (fun i => g (l, i)) x.2 else f x) =
        fun x => if x.1 = l then g x else f x := by
      funext ⟨m, i⟩
      by_cases e : m = l
      · subst e; simp
      · simp [e]
    rw [← e2]
    have go : ∀ {c d : Fin (n + 1) → Bool} {j : Nat}, Route (Links fun u => s (full l u)) c j d →
        Play (Written (ruleList Z name)) s (fun x => if x.1 = l then c x.2 else f x) 0 s
          fun x => if x.1 = l then d x.2 else f x := by
      intro c d j r
      induction r with
      | stay ok => exact .stay (fits _ ok)
      | move _ m ok ih =>
        obtain ⟨i, hi, same⟩ := m
        refine .hidden ih ⟨(l, i), by simpa using hi, fun y hx => ?_⟩ (fits _ ok)
        obtain ⟨m, x⟩ := y
        by_cases e : m = l
        · subst e
          simp [same x fun e => hx (by rw [e])]
        · simp [e]
    have p := go r
    rwa [e1] at p
  have many : ∀ L : List (Fin (k + 1)), Play (Written (ruleList Z name)) s h 0 s
      fun x => if x.1 ∈ L then g x else h x := by
    intro L
    induction L with
    | nil => simpa using Play.stay a
    | cons l L ih =>
      have p := ih.trans (one _ (written_iff.1 ih.finish).2 l)
      have e : (fun x : Help n k => if x.1 = l then g x else if x.1 ∈ L then g x else h x) =
          fun x => if x.1 ∈ l :: L then g x else h x := by
        funext x
        by_cases c : x.1 = l
        · rw [if_pos c, if_pos (by rw [c]; exact List.mem_cons_self _ _)]
        · rw [if_neg c]
          by_cases d : x.1 ∈ L
          · rw [if_pos d, if_pos (List.mem_cons_of_mem _ d)]
          · rw [if_neg d, if_neg fun e => (List.mem_cons.1 e).elim c d]
      rw [e] at p
      exact p
  have p := many (fins (k + 1))
  have e : (fun x : Help n k => if x.1 ∈ fins (k + 1) then g x else h x) = g :=
    funext fun x => if_pos (fins_complete _ _)
  rwa [e] at p

/-- **The rules say the same as `Good`, and the hidden plates never get in the way.** -/
theorem rules_same : SamePuzzle (Good (n := n) (k := k) Z name) (Written (ruleList Z name)) := by
  have shared : ∀ {s t : Piece n k → Bool}, Good Z name s → Good Z name t → OneMove s t →
      ∃ h, Written (ruleList Z name) s h ∧ Written (ruleList Z name) t h := by
    intro s t a b ⟨i, _, same⟩
    have pick : ∀ l, ∃ u, s (full l u) = true ∧ t (full l u) = true := fun l =>
      row_shared (f := fun u => s (full l u)) (g := fun u => t (full l u))
        (full_on.2 (a.some l)) (full_on.2 (b.some l)) fun u v hu hv => by
          have eu : full l u = i := Classical.byContradiction fun ne => hu (same _ ne).symm
          have ev : full l v = i := Classical.byContradiction fun ne => hv (same _ ne).symm
          exact full_inj (eu.trans ev.symm)
    refine ⟨fun x => toward (Classical.choose (pick x.1)) x.2, written_iff.2 ⟨a, fun l => ?_⟩,
      written_iff.2 ⟨b, fun l => ?_⟩⟩
    · exact links_toward (f := fun u => s (full l u)) (Classical.choose_spec (pick l)).1
    · exact links_toward (f := fun u => t (full l u)) (Classical.choose_spec (pick l)).2
  have fill : ∀ {s : Piece n k → Bool}, Good Z name s → ∃ h, Written (ruleList Z name) s h := by
    intro s a
    have pick := fun l => full_on.2 (a.some l)
    exact ⟨fun x => toward (Classical.choose (pick x.1)) x.2, written_iff.2 ⟨a, fun l =>
      links_toward (f := fun u => s (full l u)) (Classical.choose_spec (pick l))⟩⟩
  have finish : ∀ {s t : Piece n k → Bool} {j : Nat}, Route (Good Z name) s j t →
      Good Z name t := by
    intro s t j r
    cases r <;> assumption
  refine ⟨fun s => ⟨fill, fun ⟨_, a⟩ => (written_iff.1 a).1⟩, ?_⟩
  intro j s h t g a b
  constructor
  · intro p
    clear b
    induction p with
    | stay a => exact .stay (written_iff.1 a).1
    | hidden _ _ _ ih => exact ih
    | visible _ m ok ih => exact .move ih m (written_iff.1 ok).1
  · intro r
    induction r generalizing g with
    | stay _ => exact helpers_joined a b
    | move r m ok ih =>
      obtain ⟨f, fs, ft⟩ := shared (finish r) ok m
      exact (Play.visible (ih f fs) m ft).trans (helpers_joined ft b)

end rules

/-! ### The box of solid blocks -/

/-- The box of a puzzle with `k` single-use plates. -/
noncomputable def onceBox (k : Nat) (Z : Motion.Puzzle P) (name : Fin (n + 3) → P) :
    Box (Piece n k) := box (ruleList Z name)

noncomputable instance (Z : Motion.Puzzle P) (name : Fin (n + 3) → P) :
    Listed (onceBox k Z name).Part := inferInstanceAs (Listed (box (ruleList Z name)).Part)

/-- The box as a mechanism. -/
noncomputable def onceMech (k : Nat) (Z : Motion.Puzzle P) (name : Fin (n + 3) → P) : Mech P :=
  boxMech (onceBox k Z name) Piece.part (shows name)

/-- Its single-use plates. -/
noncomputable def onceKit (k : Nat) (Z : Motion.Puzzle P) (name : Fin (n + 3) → P) :
    Kit (onceMech k Z name) fun _ : Fin k => 1 := boxKit _ _ _

theorem once_same (Z : Motion.Puzzle P) (name : Fin (n + 3) → P) :
    (onceBox k Z name).Same (Good Z name) :=
  (rules_box (ruleList Z name) (rule_small Z name) rules_same).1

/-- Plays of a box as a mechanism and as walks. -/
theorem run_play {V : Type} {B : Box V} {once : Fin k → V} {read : (V → Bool) → P}
    {a : B.Part → Place} (fa : B.Fits a) {j : Nat} {b : B.Part → Place}
    (r : Run (Box.Slides B (Once once)) (fun a => read (B.look a)) a j b) :
    ∃ fb : B.Fits b, (boxMech B once read).Play ⟨a, fa⟩ j ⟨b, fb⟩ := by
  induction r with
  | stay => exact ⟨fa, .stay⟩
  | still _ h e ih =>
    obtain ⟨_, p⟩ := ih
    exact ⟨h.2.1, .still p ⟨h.2.2.1, h.2.2.2⟩ e⟩
  | turn _ h e ih =>
    obtain ⟨_, p⟩ := ih
    exact ⟨h.2.1, .turn p ⟨h.2.2.1, h.2.2.2⟩ e⟩

theorem play_run {V : Type} {B : Box V} {once : Fin k → V} {read : (V → Bool) → P}
    {a b : (boxMech B once read).State} {j : Nat} (p : (boxMech B once read).Play a j b) :
    Run (Box.Slides B (Once once)) (fun a => read (B.look a)) a.1 j b.1 := by
  induction p with
  | stay => exact .stay
  | @still j b c _ h e ih => exact .still ih ⟨b.2, c.2, h.1, h.2⟩ e
  | @turn j b c _ h e ih => exact .turn ih ⟨b.2, c.2, h.1, h.2⟩ e

theorem once_is {Z : Motion.Puzzle P} {name : Fin (n + 3) → P} (onto : ∀ p, ∃ u, name u = p)
    (w : Within Z k) : (onceMech k Z name).Is Z := by
  have same := once_same (k := k) Z name
  have refl : ∀ x : Piece n k → Bool, Once Piece.part x x := fun _ _ h => h
  constructor
  · intro p
    obtain ⟨u, rfl⟩ := onto p
    have good : Good Z name (calm (0 : Fin (k + 1)) u) := calm_good fun j m q t => w _ j m q t
    obtain ⟨a, fits, shown⟩ := (same.positions _).1 good
    refine ⟨⟨a, fits⟩, ?_⟩
    show shows name ((onceBox k Z name).look a) = _
    rw [look_of shown, calm_shows]
  · intro a j q
    have ga := (look_legal same a.2).2
    constructor
    · rintro ⟨b, p, rfl⟩
      exact good_run ((slides_iff (read := shows name) same refl a.2 b.2).1 (play_run p))
    · intro r
      obtain ⟨t, gt, e, run⟩ := good_route onto ga r
      obtain ⟨b, fb, shown⟩ := (same.positions t).1 gt
      rw [← look_of shown] at run e
      obtain ⟨fb, p⟩ := run_play a.2 ((slides_iff (read := shows name) same refl a.2 fb).2 run)
      exact ⟨⟨b, fb⟩, p, e⟩

theorem total_tick : ∀ {k : Nat} (f : Fin k → Bool) (l : Nat), l ≤ k →
    (∀ i, f i = true ↔ i.val < l) → total (fun i => (f i).toNat) = l
  | 0, _, l, le, _ => by show 0 = l; omega
  | k + 1, f, l, le, h => by
    show (f 0).toNat + total (fun i : Fin k => (f i.succ).toNat) = l
    rw [total_tick (fun i : Fin k => f i.succ) (l - 1) (by omega) fun i => by
      rw [h i.succ, Fin.val_succ]; omega]
    cases e : f 0 with
    | true =>
      have := (h 0).1 e
      have : 0 < l := this
      show 1 + (l - 1) = l
      omega
    | false =>
      have : ¬ 0 < l := fun c => by rw [(h 0).2 c] at e; exact absurd e (by simp)
      show 0 + (l - 1) = l
      omega

/-- **The box wastes nothing.** A play with `m` one-way moves pushes in exactly `m` single-use
plates. So this is the number of plates to pull out again for a reset. -/
theorem once_price {Z : Motion.Puzzle P} {name : Fin (n + 3) → P}
    {a b : (onceMech k Z name).State} {j m : Nat} (p : Shown Z (onceMech k Z name) a j m b) :
    (onceKit k Z name).spent b = (onceKit k Z name).spent a + m := by
  have same := once_same (k := k) Z name
  have count : ∀ a : (onceMech k Z name).State,
      (onceKit k Z name).spent a = inside ((onceBox k Z name).look a.1) := fun a => by
    obtain ⟨l, hl⟩ := (look_legal same a.2).2.level
    unfold inside
    rw [hl.row]
    exact total_tick (fun i => (onceBox k Z name).look a.1 (.part i)) l.val (by omega) hl
  have step : ∀ {b c : (onceMech k Z name).State}, (onceMech k Z name).step b c →
      ((onceKit k Z name).spent c = (onceKit k Z name).spent b ∧
        Tied Z ((onceMech k Z name).look b) ((onceMech k Z name).look c)) ∨
      ((onceKit k Z name).spent c = (onceKit k Z name).spent b + 1 ∧
        Falls Z ((onceMech k Z name).look b) ((onceMech k Z name).look c)) := by
    intro b c ⟨⟨q, move⟩, ok⟩
    rw [count, count]
    by_cases shown : ∃ v, (onceBox k Z name).shown v = q
    · obtain ⟨v, rfl⟩ := shown
      have r := route_one ((same.solutions 1 b.1 c.1 _ _ b.2 c.2 (look_legal same b.2).1
        (look_legal same c.2).1).mp (.visible (.stay b.2) move c.2))
      exact good_step (look_legal same b.2).2 r.2 r.1 ok
    · left
      have e := look_same move fun v hv => shown ⟨v, hv⟩
      refine ⟨by rw [e], .inl ?_⟩
      show shows name _ = shows name _
      rw [e]
  induction p with
  | stay => rfl
  | still _ h e ih =>
    rcases step h with ⟨a, _⟩ | ⟨_, a⟩
    · omega
    · rw [e] at a; exact absurd a.1 (Z.changes _)
  | both _ h _ w ih =>
    rcases step h with ⟨a, _⟩ | ⟨_, a⟩
    · omega
    · exact absurd w a.2
  | once _ h e w ih =>
    rcases step h with ⟨_, a⟩ | ⟨a, _⟩
    · exact absurd (a.resolve_left fun x => e x.symm).2 w
    · omega

theorem once_parts (Z : Motion.Puzzle P) (name : Fin (n + 3) → P) :
    size (onceBox k Z name).Part + 1 =
      (2 * k + 1) * ((n + 3) * (n + 3)) + 3 * ((k + 1) * (n + 3)) + k := by
  have h := (rules_box (ruleList (k := k) Z name) (rule_small Z name) rules_same).2.2.2
  have pieces : size (Piece n k) = k + ((k + 1) + (k + 1) * (n + 3)) := by
    show ((fins k).map _ ++ ((fins (k + 1)).map _ ++ (Listed.all : List _).map _)).length = _
    rw [List.length_append, List.length_append, List.length_map, List.length_map, List.length_map,
      fins_length, fins_length]
    have := size_prod (A := Fin (k + 1)) (B := Fin (n + 3))
    rw [size_fin, size_fin] at this
    rw [← this]
    rfl
  have rules : (ruleList (k := k) Z name).length = size (Name n k) := List.length_map _ _
  have e : size (onceBox k Z name).Part =
      size (Piece n k) + size (Help n k) + (ruleList (k := k) Z name).length := h
  have names : size (Name n k) = k + ((k + 1) * ((n + 3) * (n + 3)) +
      (k * ((n + 3) * (n + 3)) + ((k + 1) + (k + 1) * (n + 1 + 1)))) := by
    unfold Name
    rw [size_sum, size_sum, size_sum, size_sum, size_prod, size_prod, size_prod]
    simp only [size_prod, size_fin]
  have helps : size (Help n k) = (k + 1) * (n + 1) := by
    unfold Help
    rw [size_prod, size_fin, size_fin]
  rw [e, pieces, rules, names, helps]
  generalize (n + 3) * (n + 3) = q
  have e1 : (k + 1) * (n + 3) = (k + 1) * n + 3 * (k + 1) := by rw [Nat.mul_add]; omega
  have e2 : (k + 1) * (n + 1) = (k + 1) * n + (k + 1) := by rw [Nat.mul_add]; omega
  have e3 : (k + 1) * (n + 1 + 1) = (k + 1) * n + 2 * (k + 1) := by
    rw [Nat.add_assoc, Nat.mul_add]; omega
  have e4 : (2 * k + 1) * q = 2 * (k * q) + q := by rw [Nat.add_mul, Nat.mul_assoc]; omega
  have e5 : (k + 1) * q = k * q + q := Nat.succ_mul _ _
  rw [e1, e2, e3, e4, e5]
  omega

/-- **The box.** Take a puzzle with at most `N = n + 3` positions in which no route has more than
`k` one-way moves. A closed box of loose solid blocks with `k` single-use plates plays it. It has
`(2k + 1) N^2 + 3 (k + 1) N + k - 1` parts, and it can be made. -/
theorem single_use_box {Z : Motion.Puzzle P} {name : Fin (n + 3) → P}
    (onto : ∀ p, ∃ u, name u = p) (w : Within Z k) :
    (boxMech (onceBox k Z name) Piece.part (shows name)).Is Z ∧
      (∃ lo hi, (onceBox k Z name).Made lo hi) ∧
      size (onceBox k Z name).Part + 1 =
        (2 * k + 1) * ((n + 3) * (n + 3)) + 3 * ((k + 1) * (n + 3)) + k :=
  ⟨once_is onto w, ⟨_, _, (rules_box (ruleList Z name) (rule_small Z name) rules_same).2.2.1⟩,
    once_parts Z name⟩

/-- **Single-use parts of a box of solid blocks.** A finite puzzle is a box of sliding solid blocks
with `k` single-use parts exactly when none of its routes has more than `k` one-way moves. In one
direction the parts may have any shape and number, and the reading is free. In the other direction
the box is made of plates and rods. -/
theorem box_iff [Motion.Listed P] (p : P) (Z : Motion.Puzzle P) (k : Nat) :
    (∃ (V : Type) (B : Box V) (_ : Listed B.Part) (lo hi : Place) (once : Fin k → V)
      (read : (V → Bool) → P), B.Made lo hi ∧ (boxMech B once read).Is Z) ↔ Within Z k := by
  constructor
  · intro ⟨_, B, _, _, _, once, read, _, is⟩
    have := (boxKit B once read).within is
    rwa [total_one] at this
  · intro w
    let N := Motion.size P
    have onto : ∀ q, ∃ u : Fin (N + 3), ((Motion.Listed.all : List P).get? u.val).getD p = q := by
      intro q
      obtain ⟨i, hi⟩ := List.mem_iff_get?.mp (Motion.Listed.complete q)
      have lt : i < N := (List.get?_eq_some.mp hi).1
      refine ⟨⟨i, by omega⟩, ?_⟩
      show ((Motion.Listed.all : List P).get? i).getD p = q
      rw [hi]
      rfl
    obtain ⟨is, ⟨lo, hi, made⟩, _⟩ := single_use_box onto w
    exact ⟨_, _, inferInstance, lo, hi, _, _, made, is⟩

end SingleUseBox

#print axioms SingleUseBox.single_use_box
#print axioms SingleUseBox.box_iff
#print axioms SingleUseBox.once_price

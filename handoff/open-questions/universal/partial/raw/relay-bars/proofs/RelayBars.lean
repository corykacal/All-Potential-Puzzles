-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates

/-!
Straight bars in few directions, and the hidden bars they need.

Bars of one direction never cross, so no stud joins them. `Free` says that two bars have no stud in
common and `Laid` that this holds for every two bars of one direction. A relay is a hidden bar.
`Shows M P` says that the visible bars of `M` show exactly the poses in `P`. Every legal pose shows
one, the poses with one reading are joined by steps of relays alone, and every step between two
poses of `P` can be made.

* `no_star`: in `k` directions no machine without relays has one pose with more than `2k` neighbours
  and nothing else. `star_fits` shows that `2k` neighbours are possible.
* `flat_laid`, `no_star_flat`, `no_star_thick`: if studs reach the next layer only, two directions do
  as much as many, and five neighbours are never possible, even with bars of any height.
* `Shows.exact`, `no_visible_cost`: relays cost no visible move.
* `relay_moves`: a contact that relays settle costs a hidden move.
* `one_relay`: one relay serves a star with any number of tips.
* `relays_apart`: relays without studs among themselves settle one of several independent conflicts
  each. `relays_any` bounds the number of relays when they may touch each other too.
* `stars_apart`, `stars_any`: the same for `n` stars that do not interfere.

A step moves one bar by one place. See research/bars/relay_bars_median.md.
-/

namespace RelayBars
open PairGates

universe u v w

/-! ## Counting -/

/-- There is no room for more than `b` different numbers below `b`. -/
theorem pigeons : ∀ (a b : Nat) (f : Nat → Nat), (∀ i, i < a → f i < b) →
    (∀ i j, i < a → j < a → f i = f j → i = j) → a ≤ b
  | 0, _, _, _, _ => Nat.zero_le _
  | a + 1, 0, f, small, _ => absurd (small 0 (Nat.succ_pos a)) (Nat.not_lt_zero _)
  | a + 1, b + 1, f, small, inj => by
    refine Nat.succ_le_succ (pigeons a b (fun i => if f i = b then f a else f i) ?_ ?_)
    · intro i hi
      have h1 := small i (by omega)
      have h2 := small a (by omega)
      show (if f i = b then f a else f i) < b
      by_cases e : f i = b
      · rw [if_pos e]
        have ne : f a ≠ b := fun e' => by
          have := inj i a (by omega) (by omega) (e.trans e'.symm)
          omega
        omega
      · rw [if_neg e]; omega
    · intro i j hi hj e
      have back : ∀ x y, x < a → y < a → f x = f a → f y ≠ b → f a ≠ f y → True := by
        intros; trivial
      have e : (if f i = b then f a else f i) = (if f j = b then f a else f j) := e
      by_cases ei : f i = b
      · by_cases ej : f j = b
        · exact inj i j (by omega) (by omega) (ei.trans ej.symm)
        · rw [if_pos ei, if_neg ej] at e
          have := inj a j (by omega) (by omega) e
          omega
      · by_cases ej : f j = b
        · rw [if_neg ei, if_pos ej] at e
          have := inj i a (by omega) (by omega) e
          omega
        · rw [if_neg ei, if_neg ej] at e
          exact inj i j (by omega) (by omega) e

theorem pigeons_fin {a b : Nat} (f : Fin a → Fin b) (inj : ∀ i j, f i = f j → i = j) : a ≤ b := by
  refine pigeons a b (fun i => if h : i < a then (f ⟨i,h⟩).val else 0) ?_ ?_
  · intro i hi
    show (if h : i < a then (f ⟨i,h⟩).val else 0) < b
    rw [dif_pos hi]; exact (f ⟨i,hi⟩).isLt
  · intro i j hi hj e
    have e : (if h : i < a then (f ⟨i,h⟩).val else 0) = (if h : j < a then (f ⟨j,h⟩).val else 0) := e
    rw [dif_pos hi, dif_pos hj] at e
    exact congrArg Fin.val (inj _ _ (Fin.ext e))

/-! ## Directions -/

section

variable {I : Type u} [DecidableEq I] {M : Machine I} {k : Nat}

/-- No stud joins the bars `i` and `j`. -/
def Free (M : Machine I) (i j : I) : Prop :=
  ∀ x y, x ≤ M.top i → y ≤ M.top j → M.ok i j x y ∧ M.ok j i y x

/-- The bars lie in `k` directions, and studs join only bars of different directions. -/
def Laid (M : Machine I) (dir : I → Fin k) : Prop := ∀ i j, i ≠ j → dir i = dir j → Free M i j

/-- If one bar can go to `a` and another one to `b`, and no stud joins the two, then both can. -/
theorem both_steps {i j : I} {a b : Nat} {c : I → Nat} (ne : i ≠ j) (fr : Free M i j)
    (ha : M.Legal (put i a c)) (hb : M.Legal (put j b c)) : M.Legal (put i a (put j b c)) := by
  have la := ha.low i
  have lb := hb.low j
  rw [put_same] at la lb
  constructor
  · intro l
    by_cases e : l = i
    · subst e; rw [put_same]; exact la
    · rw [put_other e]; exact hb.low l
  · intro l m lm
    by_cases el : l = i
    · subst el
      have em : m ≠ l := Ne.symm lm
      rw [put_same, put_other em]
      by_cases ej : m = j
      · subst ej; rw [put_same]; exact (fr a b la lb).1
      · have h := ha.fit l m lm
        rw [put_same, put_other em] at h
        rw [put_other ej]; exact h
    · by_cases em : m = i
      · subst em
        rw [put_same, put_other el]
        by_cases ej : l = j
        · subst ej; rw [put_same]; exact (fr a b la lb).2
        · have h := ha.fit l m lm
          rw [put_same, put_other el] at h
          rw [put_other ej]; exact h
      · rw [put_other el, put_other em]; exact hb.fit l m lm

/-- One step of the bar `t.1` from the pose `c`, up if `t.2` is true and down otherwise. -/
def turn (c : I → Nat) (t : I × Bool) : I → Nat :=
  put t.1 (if t.2 then c t.1 + 1 else c t.1 - 1) c

/-- The poses that can be reached from `c` are `c` itself and its neighbours in the directions
`tip`. So the graph of poses is a star. -/
structure Star {T : Type v} (M : Machine I) (c : I → Nat) (tip : T → I × Bool) : Prop where
  legal : M.Legal c
  inj : ∀ m n, tip m = tip n → m = n
  low : ∀ m, (tip m).2 = false → 0 < c (tip m).1
  reach : ∀ q, Steps M c q ↔ q = c ∨ ∃ m, q = turn c (tip m)

theorem turn_slide {c : I → Nat} {t : I × Bool} (low : t.2 = false → 0 < c t.1) :
    Slide t.1 c (turn c t) := by
  constructor
  · unfold turn
    rw [put_same]
    cases h : t.2 with
    | true => simp
    | false => have := low h; simp; omega
  · intro j ne; exact put_other ne _ _

theorem turn_at (c : I → Nat) (t : I × Bool) (low : t.2 = false → 0 < c t.1) :
    turn c t t.1 ≠ c t.1 := by
  have := (turn_slide low).one
  omega

theorem steps_legal {p q : I → Nat} (h : Steps M p q) (lp : M.Legal p) : M.Legal q := by
  induction h with
  | stop => exact lp
  | slide _ lq _ _ ih => exact ih lq

variable {T : Type v} {c : I → Nat} {tip : T → I × Bool}

theorem Star.tip_legal (h : Star M c tip) (m : T) : M.Legal (turn c (tip m)) :=
  steps_legal ((h.reach _).2 (.inr ⟨m,rfl⟩)) h.legal

/-- In a star any two bars that can move at the centre share a stud. -/
theorem Star.touch (h : Star M c tip) {m n : T} (ne : (tip m).1 ≠ (tip n).1) :
    ¬ Free M (tip m).1 (tip n).1 := by
  intro fr
  have lm := h.tip_legal m
  have ln := h.tip_legal n
  have l := both_steps ne fr lm ln
  have s := turn_slide (h.low n)
  have far : Steps M c (put (tip m).1 (if (tip m).2 then c (tip m).1 + 1 else c (tip m).1 - 1)
      (turn c (tip n))) := by
    refine .slide h.legal ln s (.slide (i := (tip m).1) ln l ?_ (.stop _))
    have same : turn c (tip n) (tip m).1 = c (tip m).1 := put_other ne _ _
    constructor
    · rw [put_same, same]
      have := (turn_slide (h.low m)).one
      unfold turn at this
      rw [put_same] at this
      exact this
    · intro j e; exact put_other e _ _
  have at_m : ∀ x : Nat, put (tip m).1 x (turn c (tip n)) (tip m).1 = x := fun x => put_same _ _ _
  have at_n : ∀ x : Nat, put (tip m).1 x (turn c (tip n)) (tip n).1 = turn c (tip n) (tip n).1 :=
    fun x => put_other (Ne.symm ne) _ _
  have mm := turn_at c (tip m) (h.low m)
  have nn := turn_at c (tip n) (h.low n)
  unfold turn at mm
  rw [put_same] at mm
  cases (h.reach _).1 far with
  | inl e =>
    have := congrFun e (tip n).1
    rw [at_n] at this
    exact nn this
  | inr e =>
    obtain ⟨o,e⟩ := e
    have em := congrFun e (tip m).1
    have en := congrFun e (tip n).1
    rw [at_m] at em
    rw [at_n] at en
    by_cases x : (tip o).1 = (tip m).1
    · have : turn c (tip o) (tip n).1 = c (tip n).1 := put_other (fun y => ne (x.symm.trans y.symm)) _ _
      exact nn (en.trans this)
    · have : turn c (tip o) (tip m).1 = c (tip m).1 := put_other (fun y => x y.symm) _ _
      exact mm (em.trans this)

/-- **A star with more than `2k` tips needs a relay in `k` directions**, with any number of visible
bars of any length. -/
theorem no_star {n : Nat} {tip : Fin n → I × Bool} {dir : I → Fin k} (laid : Laid M dir)
    (big : 2 * k < n) : ¬ Star M c tip := by
  intro h
  have room : ∀ m, 2 * (dir (tip m).1).val + (if (tip m).2 then 1 else 0) < 2 * k := by
    intro m
    have := (dir (tip m).1).isLt
    split <;> omega
  have := pigeons_fin (fun m => (⟨_,room m⟩ : Fin (2 * k))) ?_
  · omega
  · intro m o e
    have e : 2 * (dir (tip m).1).val + (if (tip m).2 then 1 else 0) =
        2 * (dir (tip o).1).val + (if (tip o).2 then 1 else 0) := congrArg Fin.val e
    have d : dir (tip m).1 = dir (tip o).1 := Fin.ext (by split at e <;> split at e <;> omega)
    have b : (tip m).2 = (tip o).2 := by
      cases x : (tip m).2 <;> cases y : (tip o).2 <;> simp [x,y] at e ⊢ <;> omega
    by_cases ne : (tip m).1 = (tip o).1
    · exact h.inj m o (Prod.ext ne b)
    · exact absurd (laid _ _ ne d) (h.touch ne)

/-- `k` bars with three places, one in each direction. Any two of them have four studs, one at each
corner, so at most one bar is off its middle place. -/
def cross (k : Nat) : Machine (Fin k) where
  top _ := 2
  ok _ _ x y := x = 1 ∨ y = 1

/-- The bound is sharp. `k` bars in `k` directions show a star with `2k` tips and need no relay. -/
theorem star_fits (k : Nat) : Laid (cross k) (fun i => i) ∧
    Star (cross k) (fun _ => 1) (fun t : Fin k × Bool => t) := by
  have one : ∀ t : Fin k × Bool, (cross k).Legal (turn (fun _ => 1) t) := by
    intro t
    constructor
    · intro i
      show turn _ t i ≤ 2
      unfold turn put
      split <;> (try split) <;> omega
    · intro i j ne
      show turn _ t i = 1 ∨ turn _ t j = 1
      unfold turn
      by_cases e : i = t.1
      · exact .inr (put_other (fun x => ne (e.trans x.symm)) _ _)
      · exact .inl (put_other e _ _)
  have mid : (cross k).Legal (fun _ => 1) := ⟨fun _ => by show 1 ≤ 2; omega,fun _ _ _ => .inl rfl⟩
  refine ⟨fun i j ne e => absurd e ne,mid,fun _ _ e => e,fun _ _ => by show 0 < 1; omega,?_⟩
  intro q
  constructor
  · intro h
    have lq := steps_legal h mid
    by_cases e : ∃ i, q i ≠ 1
    · obtain ⟨i,hi⟩ := e
      refine .inr ⟨(i,decide (q i = 2)),?_⟩
      have low := lq.low i
      have low : q i ≤ 2 := low
      funext j
      show q j = put i (if decide (q i = 2) then 1 + 1 else 1 - 1) (fun _ => 1) j
      by_cases ji : j = i
      · subst ji; rw [put_same]
        by_cases two : q j = 2
        · simp [two]
        · simp [two]; omega
      · rw [put_other ji]
        cases lq.fit j i ji with
        | inl h => exact h
        | inr h => exact absurd h hi
    · refine .inl (funext fun i => Classical.byContradiction fun h => e ⟨i,h⟩)
  · intro h
    cases h with
    | inl e => rw [e]; exact .stop _
    | inr e =>
      obtain ⟨t,e⟩ := e
      rw [e]
      exact .slide mid (one t) (turn_slide fun _ => by show 0 < 1; omega) (.stop _)

/-! ## Layers -/

/-- If every stud joins two neighbouring layers, then odd and even layers are as good as two
directions. Further layers and directions add nothing. -/
theorem flat_laid {layer : I → Nat} (stud : ∀ i j, i ≠ j → ¬ Free M i j →
    layer i = layer j + 1 ∨ layer j = layer i + 1) :
    Laid M (fun i => (⟨layer i % 2,Nat.mod_lt _ (by omega)⟩ : Fin 2)) := by
  intro i j ne e
  have e : layer i % 2 = layer j % 2 := congrArg Fin.val e
  apply Classical.byContradiction
  intro h
  have := stud i j ne h
  omega

/-- With studs that reach the next layer only, a star with five tips needs a relay in any number of
directions and layers. -/
theorem no_star_flat {n : Nat} {tip : Fin n → I × Bool} {layer : I → Nat}
    (stud : ∀ i j, i ≠ j → ¬ Free M i j → layer i = layer j + 1 ∨ layer j = layer i + 1)
    (big : 4 < n) : ¬ Star M c tip :=
  no_star (flat_laid stud) (by omega)

/-- The same when a bar may fill several layers, from `lo` to `hi`, and a stud joins the top of one
bar to the bottom of another. -/
theorem no_star_thick {n : Nat} {tip : Fin n → I × Bool} {lo hi : I → Nat}
    (thick : ∀ i, lo i ≤ hi i)
    (stud : ∀ i j, i ≠ j → ¬ Free M i j → lo i = hi j + 1 ∨ lo j = hi i + 1)
    (big : 4 < n) : ¬ Star M c tip := by
  intro h
  have third : ∀ a b : I, ∃ m, (tip m).1 ≠ a ∧ (tip m).1 ≠ b := by
    intro a b
    apply Classical.byContradiction
    intro none
    have two : ∀ m, (tip m).1 = a ∨ (tip m).1 = b := by
      intro m
      by_cases x : (tip m).1 = a
      · exact .inl x
      · exact .inr (Classical.byContradiction fun y => none ⟨m,x,y⟩)
    have room : ∀ m, (if (tip m).1 = a then 2 else 0) + (if (tip m).2 then 1 else 0) < 4 := by
      intro m; split <;> split <;> omega
    have := pigeons_fin (fun m => (⟨_,room m⟩ : Fin 4)) ?_
    · omega
    · intro m o e
      have e : (if (tip m).1 = a then 2 else 0) + (if (tip m).2 then 1 else 0) =
          (if (tip o).1 = a then 2 else 0) + (if (tip o).2 then 1 else 0) := congrArg Fin.val e
      have b' : (tip m).2 = (tip o).2 := by
        cases x : (tip m).2 <;> cases y : (tip o).2 <;> simp [x,y] at e ⊢ <;>
          (split at e <;> split at e <;> omega)
      have a' : (tip m).1 = (tip o).1 := by
        by_cases x : (tip m).1 = a <;> by_cases y : (tip o).1 = a
        · exact x.trans y.symm
        · rw [if_pos x, if_neg y] at e; split at e <;> split at e <;> omega
        · rw [if_neg x, if_pos y] at e; split at e <;> split at e <;> omega
        · exact ((two m).resolve_left x).trans ((two o).resolve_left y).symm
      exact h.inj m o (Prod.ext a' b')
  obtain ⟨m,_,_⟩ := third (tip ⟨0,by omega⟩).1 (tip ⟨0,by omega⟩).1
  obtain ⟨n,nm,_⟩ := third (tip m).1 (tip m).1
  obtain ⟨o,om,on⟩ := third (tip m).1 (tip n).1
  have t1 := stud _ _ nm (h.touch nm)
  have t2 := stud _ _ om (h.touch om)
  have t3 := stud _ _ on (h.touch on)
  have := thick (tip m).1
  have := thick (tip n).1
  have := thick (tip o).1
  omega

end

end RelayBars

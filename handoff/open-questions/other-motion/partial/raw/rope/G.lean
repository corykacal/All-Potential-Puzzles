-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import A

namespace ThickRope
open Motion

/-! ### A rope with both ends tied -/

/-- The moves of a ghost rope on a square grid. It may stretch, touch itself and run through itself,
but it can't run through a post. Post number `i` fills the square with the lower left corner
`(3 i, 0)`. A rope is the list of its grid points. It may grow or lose a spike, and it may jump over
a square without a post. The tip of a spike may be anywhere. Its two ends stay where they are. -/
inductive Slip (n : Nat) : List (Int × Int) → List (Int × Int) → Prop
  | spike (a b : List (Int × Int)) (u v : Int × Int) : Slip n (a ++ u :: b) (a ++ u :: v :: u :: b)
  | jump (a b : List (Int × Int)) (x y x' y' : Int) : (x' = x + 1 ∨ x = x' + 1) →
      (y' = y + 1 ∨ y = y' + 1) → (∀ i : Nat, i < n → ¬ (min x x' = 3 * i ∧ min y y' = 0)) →
      Slip n (a ++ (x, y) :: (x', y) :: (x', y') :: b) (a ++ (x, y) :: (x, y') :: (x', y') :: b)

/-- The ghost rope as a mechanism. Nothing is shown. -/
def ghost (n : Nat) : Mech Unit where
  State := List (Int × Int)
  step s t := Slip n s t ∨ Slip n t s
  look _ := ()

/-- How one step of the rope crosses the line that runs straight up from the post at `p`. -/
def cross (p : Int) (u v : Int × Int) : Int :=
  if u.2 = v.2 ∧ 1 ≤ u.2 then
    if v.1 = p ∧ u.1 = p + 1 then 1 else if v.1 = p + 1 ∧ u.1 = p then -1 else 0
  else 0

theorem cross_upright {p x y y' : Int} (h : y ≠ y') : cross p (x, y) (x, y') = 0 :=
  if_neg fun c => h c.1

theorem cross_low {p x x' y y' : Int} (h : y < 1) : cross p (x, y) (x', y') = 0 :=
  if_neg fun c => absurd c.2 (by simp only; omega)

theorem cross_aside {p x x' y y' : Int} (h : ¬ (x' = p ∧ x = p + 1)) (h' : ¬ (x' = p + 1 ∧ x = p)) :
    cross p (x, y) (x', y') = 0 := by
  simp only [cross]
  rw [if_neg h, if_neg h', ite_self]

theorem cross_high {p x x' y y' : Int} (h : 1 ≤ y) (h' : 1 ≤ y') :
    cross p (x, y) (x', y) = cross p (x, y') (x', y') := by
  simp [cross, h, h']

/-- How often the rope passes above the post, counted with its direction. -/
def above (p : Int) : List (Int × Int) → Int
  | u :: v :: l => cross p u v + above p (v :: l)
  | _ => 0

theorem above_split (p : Int) (u : Int × Int) (b : List (Int × Int)) : ∀ a,
    above p (a ++ u :: b) = above p (a ++ [u]) + above p (u :: b)
  | [] => by simp [above]
  | [x] => by simp [above]
  | x :: y :: a => by
    have h : above p (y :: (a ++ u :: b)) = above p (y :: (a ++ [u])) + above p (u :: b) :=
      above_split p u b (y :: a)
    show cross p x y + above p (y :: (a ++ u :: b)) =
      cross p x y + above p (y :: (a ++ [u])) + above p (u :: b)
    rw [h, Int.add_assoc]

theorem above_slip {n : Nat} {s t : List (Int × Int)} (h : Slip n s t) (i : Nat) (hi : i < n) :
    above (3 * i) s = above (3 * i) t := by
  cases h with
  | spike a b u v =>
    rw [above_split _ u b, above_split _ u (v :: u :: b)]
    have : cross (3 * i) u v + cross (3 * i) v u = 0 := by
      unfold cross
      repeat' split
      all_goals omega
    simp only [above]
    omega
  | jump a b x y x' y' hx hy free =>
    rw [above_split _ _ ((x', y) :: _), above_split _ _ ((x, y') :: _)]
    have free := free i hi
    have flat : cross (3 * i) (x, y) (x', y) = cross (3 * i) (x, y') (x', y') := by
      by_cases h : 1 ≤ y
      · by_cases h' : 1 ≤ y'
        · exact cross_high h h'
        · rw [Int.min_def, Int.min_def] at free
          split at free <;> split at free <;>
            rw [cross_aside (by omega) (by omega), cross_aside (by omega) (by omega)]
      · by_cases h' : 1 ≤ y'
        · rw [Int.min_def, Int.min_def] at free
          split at free <;> split at free <;>
            rw [cross_aside (by omega) (by omega), cross_aside (by omega) (by omega)]
        · rw [cross_low (by omega), cross_low (by omega)]
    have : cross (3 * i) (x', y) (x', y') = 0 := cross_upright (by omega)
    have : cross (3 * i) (x, y) (x, y') = 0 := cross_upright (by omega)
    simp only [above]
    omega

theorem above_play {n : Nat} {s t : (ghost n).State} {k : Nat} (p : (ghost n).Play s k t)
    (i : Nat) (hi : i < n) : above (3 * i) s = above (3 * i) t := by
  induction p with
  | stay => rfl
  | still _ h _ ih | turn _ h _ ih =>
    rcases h with h | h
    · exact ih.trans (above_slip h i hi)
    · exact ih.trans (above_slip h i hi).symm

/-- Two grid points side by side. -/
def Side (u v : Int × Int) : Prop :=
  (u.1 = v.1 ∧ (u.2 = v.2 + 1 ∨ v.2 = u.2 + 1)) ∨ (u.2 = v.2 ∧ (u.1 = v.1 + 1 ∨ v.1 = u.1 + 1))

/-- A real rope on the grid runs from point to neighboring point and meets no point twice. -/
inductive Real (u : Int × Int) : List (Int × Int) → Prop
  | start : Real u [u]
  | on {v w l} : Real u (v :: l) → Side w v → w ∉ v :: l → Real u (w :: v :: l)

/-- The rope that passes each post above or below. -/
def weave : List Bool → List (Int × Int)
  | [] => [(0, 0)]
  | true :: bs => (3 * bs.length + 3, 0) :: (3 * bs.length + 2, 0) :: (3 * bs.length + 1, 0) ::
      (3 * bs.length + 1, 1) :: (3 * bs.length, 1) :: weave bs
  | false :: bs => (3 * bs.length + 3, 0) :: (3 * bs.length + 2, 0) :: (3 * bs.length + 1, 0) ::
      weave bs

theorem weave_real : ∀ bs : List Bool, Real (0, 0) (weave bs) ∧
    (∃ l, weave bs = (3 * (bs.length : Int), 0) :: l) ∧ (weave bs).length ≤ 5 * bs.length + 1 ∧
    ∀ x y, (x, y) ∈ weave bs → x ≤ 3 * bs.length ∧ (x = 3 * bs.length → y = 0)
  | [] => by
    refine ⟨.start, ⟨[], rfl⟩, Nat.le_refl _, fun x y h => ?_⟩
    simp only [weave, List.mem_singleton, Prod.mk.injEq] at h
    simp only [List.length_nil]
    omega
  | b :: bs => by
    obtain ⟨r, ⟨l, top⟩, len, low⟩ := weave_real bs
    have no : ∀ x y : Int, (3 * (bs.length : Int) < x ∨ x = 3 * bs.length ∧ y ≠ 0) →
        (x, y) ∉ weave bs := by
      intro x y h m
      have := low x y m
      omega
    have n1 := no (3 * bs.length) 1 (.inr ⟨rfl, by decide⟩)
    have n2 := no (3 * bs.length + 1) 1 (.inl (by omega))
    have n3 := no (3 * bs.length + 1) 0 (.inl (by omega))
    have n4 := no (3 * bs.length + 2) 0 (.inl (by omega))
    have n5 := no (3 * bs.length + 3) 0 (.inl (by omega))
    have first : ∀ u : Int × Int, Side u (3 * (bs.length : Int), 0) → u ∉ weave bs →
        Real (0, 0) (u :: weave bs) := by
      intro u d n
      rw [top] at r n ⊢
      exact .on r d n
    cases b with
    | true =>
      refine ⟨?_, ⟨_, rfl⟩, ?_, ?_⟩
      · refine .on (.on (.on (.on (first _ ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
        all_goals try simp only [Side, List.mem_cons, Prod.mk.injEq, n1, n2, n3, n4, n5, or_false,
          not_false_eq_true, true_and]
        all_goals first
          | omega
          | (simp; done)
          | (simp; omega)
      · simp only [weave, List.length_cons]; omega
      · intro x y h
        simp only [weave, List.mem_cons, Prod.mk.injEq] at h
        simp only [List.length_cons]
        rcases h with h | h | h | h | h | h
        all_goals first
          | omega
          | (have := low x y h; omega)
    | false =>
      refine ⟨?_, ⟨_, rfl⟩, ?_, ?_⟩
      · refine .on (.on (first _ ?_ ?_) ?_ ?_) ?_ ?_
        all_goals try simp only [Side, List.mem_cons, Prod.mk.injEq, n1, n2, n3, n4, n5, or_false,
          not_false_eq_true, true_and]
        all_goals first
          | omega
          | (simp; done)
          | (simp; omega)
      · simp only [weave, List.length_cons]; omega
      · intro x y h
        simp only [weave, List.mem_cons, Prod.mk.injEq] at h
        simp only [List.length_cons]
        rcases h with h | h | h | h
        all_goals first
          | omega
          | (have := low x y h; omega)

theorem above_cons (p : Int) (b : Bool) (bs : List Bool) : above p (weave (b :: bs)) =
    (if b then cross p (3 * (bs.length : Int) + 1, 1) (3 * bs.length, 1) else 0) +
      above p (weave bs) := by
  obtain ⟨_, ⟨l, top⟩, _, _⟩ := weave_real bs
  cases b
  · simp only [weave]
    rw [top]
    simp only [above]
    rw [cross_low (by decide), cross_low (by decide), cross_low (by decide)]
    simp
  · simp only [weave]
    rw [top]
    simp only [above]
    rw [cross_low (by decide), cross_low (by decide), cross_low (by decide),
      cross_upright (x := 3 * (bs.length : Int)) (by decide)]
    simp

theorem above_weave (p : Int) : ∀ bs : List Bool, 3 * (bs.length : Int) ≤ p →
    above p (weave bs) = 0
  | [], _ => rfl
  | b :: bs, h => by
    simp only [List.length_cons] at h
    rw [above_cons, above_weave p bs (by omega), cross_aside (by omega) (by omega)]
    cases b <;> rfl

theorem above_old (i : Nat) (b : Bool) (bs : List Bool) (h : i < bs.length) :
    above (3 * i) (weave (b :: bs)) = above (3 * i) (weave bs) := by
  rw [above_cons, cross_aside (by omega) (by omega)]
  cases b <;> simp

/-- The count says on which side of the last post the rope runs. -/
theorem above_new (b : Bool) (bs : List Bool) :
    above (3 * bs.length) (weave (b :: bs)) = if b then 1 else 0 := by
  rw [above_cons, above_weave _ bs (Int.le_refl _)]
  cases b
  · rfl
  · simp [cross]

theorem weave_eq : ∀ bs cs : List Bool, bs.length = cs.length →
    (∀ i : Nat, i < bs.length → above (3 * i) (weave bs) = above (3 * i) (weave cs)) → bs = cs
  | [], [], _, _ => rfl
  | b :: bs, c :: cs, len, h => by
    have len : bs.length = cs.length := by simpa using len
    have top := h bs.length (by simp)
    rw [above_new, len, above_new] at top
    have e : b = c := by revert top; cases b <;> cases c <;> simp
    have e' := weave_eq bs cs len fun i hi => by
      have := h i (by simp only [List.length_cons]; omega)
      rwa [above_old i b bs hi, above_old i c cs (by omega)] at this
    rw [e, e']

/-- **Tied at both ends, a rope holds one bit for each post.** For each list of `n` sides there is a
rope on the grid that passes the posts on these sides. It meets no point twice, it has at most
`5 n + 1` points and it runs from `(0, 0)` to `(3 n, 0)`. No play leads from one of these ropes to
another one, even if the rope may stretch without end and run through itself. -/
theorem tied_rope (bs cs : List Bool) (len : bs.length = cs.length) :
    (Real (0, 0) (weave bs) ∧ (∃ l, weave bs = (3 * (bs.length : Int), 0) :: l) ∧
      (weave bs).length ≤ 5 * bs.length + 1) ∧
    ∀ k, (ghost bs.length).Play (weave bs) k (weave cs) → bs = cs := by
  obtain ⟨a, b, c, _⟩ := weave_real bs
  exact ⟨⟨a, b, c⟩, fun k p => weave_eq bs cs len fun i hi => above_play p i hi⟩

end ThickRope
#print axioms ThickRope.tied_rope

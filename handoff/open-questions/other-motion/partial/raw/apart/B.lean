-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace TakeApart
open Motion

variable {I : Type}

/-! ### Solutions -/

/-- Every move takes one part out or puts one part back. -/
def Single (Z : Puzzle (Out I)) : Prop :=
  ∀ S S', Z.move S S' → ∃ i, S' i ≠ S i ∧ ∀ j, j ≠ i → S' j = S j

/-- The same puzzle when parts may only be taken out. -/
def outward (Z : Puzzle (Out I)) : Puzzle (Out I) :=
  ⟨fun S S' => Z.move S S' ∧ Sub S S', fun p h => Z.changes p h.1⟩

theorem route_trans {P : Type} {Z : Puzzle P} {p q r : P} {k m : Nat} (a : Z.Route p k q)
    (b : Z.Route q m r) : Z.Route p (k + m) r := by
  induction b with
  | stay => exact a
  | move _ h ih => exact .move ih h

theorem route_back {Z : Puzzle (Out I)} (law : Lawful Z) {p q : Out I} {k : Nat}
    (a : Z.Route p k q) : Z.Route q k p := by
  induction a with
  | stay => exact .stay
  | @move k q r _ h ih =>
    have := route_trans (route_one.2 (law.back _ _ h)) ih
    rwa [Nat.add_comm] at this

theorem route_out {Z : Puzzle (Out I)} {p q : Out I} {k : Nat}
    (a : (outward Z).Route p k q) : Z.Route p k q := by
  induction a with
  | stay => exact .stay
  | move _ h ih => exact .move ih h.1

theorem sub_out {Z : Puzzle (Out I)} {p q : Out I} {k : Nat}
    (a : (outward Z).Route p k q) : Sub p q := by
  induction a with
  | stay => exact fun _ h => h
  | move _ h ih => exact fun i x => h.2 i (ih i x)

theorem plus_sub {S S' : Out I} (T : Out I) (h : Sub S S') : Sub (plus S T) (plus S' T) := by
  intro i x
  simp only [plus, Bool.or_eq_true] at x ⊢
  exact x.imp (h i) id

theorem plus_comm (S T : Out I) : plus S T = plus T S := by
  funext i; exact Bool.or_comm _ _

/-- Taking parts out still works when more parts are out. -/
theorem outward_more {Z : Puzzle (Out I)} (law : Lawful Z) (T : Out I) {p q : Out I} {k : Nat}
    (a : (outward Z).Route p k q) :
    ∃ m, m ≤ k ∧ (outward Z).Route (plus p T) m (plus q T) := by
  induction a with
  | stay => exact ⟨0, Nat.le_refl _, .stay⟩
  | @move k q r _ h ih =>
    obtain ⟨m, mk, a⟩ := ih
    by_cases e : plus q T = plus r T
    · exact ⟨m, Nat.le_succ_of_le mk, e ▸ a⟩
    · exact ⟨m + 1, Nat.succ_le_succ mk, .move a ⟨law.more _ _ T h.1 e, plus_sub T h.2⟩⟩

/-- **No wrong first move.** From the start `o` one may take out parts and reach `S`, and another
order would reach `T`. Then from `S` all parts of `T` can still be taken out, and nothing has to go
back. -/
theorem no_wrong_move {Z : Puzzle (Out I)} (law : Lawful Z) {o S T : Out I} {k m : Nat}
    (a : (outward Z).Route o k S) (b : (outward Z).Route o m T) :
    ∃ j, j ≤ m ∧ (outward Z).Route S j (plus T S) := by
  obtain ⟨j, jm, r⟩ := outward_more law S b
  rw [plus_comm o S, plus_eq (sub_out a)] at r
  exact ⟨j, jm, r⟩

/-- **First take out, then put back.** Every solution can be replaced by one that is not longer. It
first takes parts out until the parts of some `C` are out, and then only puts parts back. So each
part goes out at most once and goes in at most once. -/
theorem out_first {Z : Puzzle (Out I)} (law : Lawful Z) (single : Single Z) {A B : Out I} {k : Nat}
    (a : Z.Route A k B) : ∃ C m j, m + j ≤ k ∧ (outward Z).Route A m C ∧
      (outward Z).Route B j C := by
  induction a with
  | stay => exact ⟨A, 0, 0, Nat.le_refl _, .stay, .stay⟩
  | @move k q r _ h ih =>
    obtain ⟨C, m, j, le, up, dn⟩ := ih
    obtain ⟨i, ne, same⟩ := single _ _ h
    cases c : q i
    · have sub : Sub q r := fun x hx => by
        by_cases e : x = i
        · rw [e, c] at hx; cases hx
        · rw [same x e]; exact hx
      obtain ⟨j', jj, dn'⟩ := outward_more law r dn
      rw [plus_comm q r, plus_eq sub] at dn'
      have e1 : plus q C = C := by rw [plus_comm]; exact plus_eq (sub_out dn)
      by_cases e : C = plus C r
      · exact ⟨plus C r, m, j', by omega, e ▸ up, dn'⟩
      · refine ⟨plus C r, m + 1, j', by omega, .move up ⟨?_, ?_⟩, dn'⟩
        · have := law.more _ _ C h (by rw [e1, plus_comm r C]; exact e)
          rwa [e1, plus_comm r C] at this
        · intro x hx; simp [plus, hx]
    · have sub : Sub r q := fun x hx => by
        by_cases e : x = i
        · rw [e]; exact c
        · rw [← same x e]; exact hx
      have one : (outward Z).Route r 1 q := route_one.2 ⟨law.back _ _ h, sub⟩
      exact ⟨C, m, 1 + j, by omega, up, route_trans one dn⟩

/-! ### Counting parts -/

/-- How many parts are out. -/
def count : {n : Nat} → Out (Fin n) → Nat
  | 0, _ => 0
  | _ + 1, S => (if S 0 then 1 else 0) + count fun i => S i.succ

theorem count_le : ∀ {n : Nat} (S : Out (Fin n)), count S ≤ n
  | 0, _ => Nat.le_refl _
  | n + 1, S => by
    have := count_le fun i => S i.succ
    unfold count
    split <;> omega

theorem count_mono : ∀ {n : Nat} {S T : Out (Fin n)}, Sub S T → count S ≤ count T
  | 0, _, _, _ => Nat.le_refl _
  | n + 1, S, T, h => by
    have := count_mono (S := fun i => S i.succ) (T := fun i => T i.succ) fun i => h i.succ
    have h0 := h 0
    unfold count
    split <;> split <;> simp_all <;> omega

theorem count_lt : ∀ {n : Nat} {S T : Out (Fin n)}, Sub S T → S ≠ T → count S < count T
  | 0, _, _, _, ne => absurd (funext fun i => i.elim0) ne
  | n + 1, S, T, h, ne => by
    have le := count_mono (S := fun i => S i.succ) (T := fun i => T i.succ) fun i => h i.succ
    have h0 := h 0
    by_cases e : (fun i => S (Fin.succ i)) = fun i => T (Fin.succ i)
    · have e0 : S 0 ≠ T 0 := fun z => ne (funext fun i => by
        refine Fin.cases z (fun i => congrFun e i) i)
      unfold count
      rw [e]
      cases a : S 0 <;> cases b : T 0 <;> simp_all
    · have := count_lt (S := fun i => S i.succ) (T := fun i => T i.succ) (fun i => h i.succ) e
      unfold count
      cases a : S 0 <;> cases b : T 0 <;> simp_all <;> omega

theorem outward_count {n : Nat} {Z : Puzzle (Out (Fin n))} {p q : Out (Fin n)} {k : Nat}
    (a : (outward Z).Route p k q) : k + count p ≤ count q := by
  induction a with
  | stay => exact Nat.le_of_eq (Nat.zero_add _)
  | @move k q r _ h ih =>
    have := count_lt h.2 fun e => Z.changes q (by have := h.1; rwa [← e] at this)
    omega

/-- **Such puzzles are never long.** With `n` parts a shortest solution has fewer than `2 n`
moves. -/
theorem short {n : Nat} {Z : Puzzle (Out (Fin n))} (law : Lawful Z) (single : Single Z)
    {A B : Out (Fin n)} {k : Nat} (a : Z.Route A k B) (ne : A ≠ B) :
    ∃ j, j ≤ k ∧ j < 2 * n ∧ Z.Route A j B := by
  obtain ⟨C, m, j, le, up, dn⟩ := out_first law single a
  refine ⟨m + j, le, ?_, route_trans (route_out up) (route_back law (route_out dn))⟩
  have h1 := outward_count up
  have h2 := outward_count dn
  have h3 := count_le C
  have h4 : 0 < count A + count B := by
    by_cases h : count A = 0
    · by_cases h' : count B = 0
      · refine absurd (funext fun i => ?_) ne
        have zero : ∀ {S : Out (Fin n)}, count S = 0 → S i = false := by
          intro S z
          cases c : S i
          · rfl
          · have := count_lt (S := fun _ => false) (T := S) (fun _ h => by cases h)
              (fun e => by rw [← e] at c; cases c)
            omega
        rw [zero h, zero h']
      · omega
    · omega
  omega

/-! ### Which collections can come out without putting anything back -/

/-- Nothing is out. -/
def none' : Out I := fun _ => false

theorem plus_assoc (S T U : Out I) : plus (plus S T) U = plus S (plus T U) := by
  funext i; exact Bool.or_assoc _ _ _

/-- **With groups: exactly the families closed under union.** Several parts may leave together.
The collections that can be taken out from the closed puzzle without putting anything back are
exactly a family that contains the empty collection and the union of any two of its members. -/
theorem union_families (F : Out I → Prop) :
    (F none' ∧ ∀ S T, F S → F T → F (plus S T)) ↔
      ∃ Z : Puzzle (Out I), Lawful Z ∧ ∀ S, F S ↔ ∃ k, (outward Z).Route none' k S := by
  constructor
  · intro ⟨h0, hu⟩
    refine ⟨⟨fun S S' => S ≠ S' ∧ ∃ A, F A ∧ (S' = plus S A ∨ S = plus S' A),
      fun _ h => h.1 rfl⟩, ⟨fun S S' ⟨ne, A, fa, h⟩ => ⟨ne.symm, A, fa, h.symm⟩, ?_⟩, ?_⟩
    · intro S S' T ⟨_, A, fa, h⟩ ne
      have sw : ∀ U : Out I, plus (plus U A) T = plus (plus U T) A := fun U => by
        rw [plus_assoc, plus_comm A T, ← plus_assoc]
      refine ⟨ne, A, fa, h.imp (fun e => ?_) fun e => ?_⟩ <;> rw [e, sw]
    · intro S
      constructor
      · intro fs
        have e : S = plus none' S := by funext i; simp [plus, none']
        by_cases z : none' = S
        · exact ⟨0, z ▸ .stay⟩
        · exact ⟨1, route_one.2 ⟨⟨z, S, fs, .inl e⟩, fun i h => by cases h⟩⟩
      · intro ⟨k, r⟩
        induction r with
        | stay => exact h0
        | @move k q r _ h ih =>
          obtain ⟨⟨ne, A, fa, e⟩, sub⟩ := h
          rcases e with e | e
          · rw [e]; exact hu _ _ ih fa
          · refine absurd (funext fun i => ?_) ne
            have h1 := sub i
            have h2 := congrFun e i
            simp only [plus] at h2
            cases a : q i <;> cases b : r i <;> simp_all
  · intro ⟨Z, law, h⟩
    refine ⟨(h _).2 ⟨0, .stay⟩, fun S T fs ft => (h _).2 ?_⟩
    obtain ⟨k, a⟩ := (h S).1 fs
    obtain ⟨m, b⟩ := (h T).1 ft
    obtain ⟨j, _, r⟩ := no_wrong_move law a b
    rw [plus_comm] at r
    exact ⟨_, route_trans a r⟩

/-- The collection `S` and the part `i`. -/
def add {n : Nat} (S : Out (Fin n)) (i : Fin n) : Out (Fin n) := fun j => S j || decide (j = i)

/-- **One part at a time: exactly the antimatroids.** The collections that can be taken out one
part after the other, without putting anything back, are exactly a family with three properties. It
contains the empty collection. It contains the union of any two members. Every other member has a
part that can be left out, so that the rest is a member again. -/
theorem single_families {n : Nat} (F : Out (Fin n) → Prop) :
    (F none' ∧ (∀ S T, F S → F T → F (plus S T)) ∧
      ∀ S, F S → S ≠ none' → ∃ A i, F A ∧ A i = false ∧ S = add A i) ↔
      ∃ Z : Puzzle (Out (Fin n)), Lawful Z ∧ Single Z ∧
        ∀ S, F S ↔ ∃ k, (outward Z).Route none' k S := by
  constructor
  · intro ⟨h0, hu, ha⟩
    let go : Out (Fin n) → Out (Fin n) → Prop := fun S S' =>
      ∃ A i, F A ∧ F (add A i) ∧ Sub A S ∧ S i = false ∧ S' = add S i
    have irr : ∀ S, ¬ go S S := fun S ⟨A, i, _, _, _, c, e⟩ => by
      have := congrFun e i
      simp [add, c] at this
    have more : ∀ {S S'} (T), go S S' → plus S T ≠ plus S' T → go (plus S T) (plus S' T) := by
      intro S S' T ⟨A, i, fa, fi, sub, c, e⟩ ne
      subst e
      have ti : T i = false := by
        cases t : T i
        · rfl
        · refine absurd (funext fun j => ?_) ne
          by_cases e : j = i
          · subst e; simp [plus, t]
          · simp [plus, add, e]
      refine ⟨A, i, fa, fi, fun j h => by simp [plus, sub j h], by simp [plus, c, ti], ?_⟩
      funext j
      simp only [plus, add]
      cases S j <;> cases T j <;> simp
    refine ⟨⟨fun S S' => go S S' ∨ go S' S, fun S h => h.elim (irr S) (irr S)⟩,
      ⟨fun _ _ h => h.symm, fun S S' T h ne => h.imp (fun h => more T h ne)
        fun h => more T h ne.symm⟩, ?_, ?_⟩
    · intro S S' h
      rcases h with ⟨A, i, _, _, _, c, e⟩ | ⟨A, i, _, _, _, c, e⟩
      · subst e
        exact ⟨i, by simp [add, c], fun j h => by simp [add, h]⟩
      · subst e
        exact ⟨i, by simp [add, c], fun j h => by simp [add, h]⟩
    · intro S
      constructor
      · have all : ∀ m S, count S ≤ m → F S → ∃ k, (outward ⟨fun S S' => go S S' ∨ go S' S,
            fun S h => h.elim (irr S) (irr S)⟩).Route none' k S := by
          intro m
          induction m with
          | zero =>
            intro S c _
            by_cases z : none' = S
            · exact ⟨0, z ▸ .stay⟩
            · have := count_lt (S := none') (T := S) (fun _ h => by cases h) z
              omega
          | succ m ih =>
            intro S c fs
            by_cases z : S = none'
            · exact ⟨0, z ▸ .stay⟩
            · obtain ⟨A, i, fa, c', e⟩ := ha S fs z
              have sub : Sub A S := fun j h => by rw [e]; simp [add, h]
              have := count_lt sub fun e' => by
                have := congrFun e i
                rw [← e'] at this
                simp [add, c'] at this
              obtain ⟨k, r⟩ := ih A (by omega) fa
              exact ⟨k + 1, .move r ⟨.inl ⟨A, i, fa, e ▸ fs, fun _ h => h, c', e⟩, sub⟩⟩
        exact all _ S (Nat.le_refl _)
      · intro ⟨k, r⟩
        induction r with
        | stay => exact h0
        | @move k q r _ h ih =>
          obtain ⟨h, sub⟩ := h
          rcases h with ⟨A, i, fa, fi, s, c, e⟩ | ⟨A, i, _, _, _, c, e⟩
          · have : r = plus q (add A i) := by
              rw [e]; funext j
              have := s j
              simp only [plus, add]
              cases a : q j <;> cases b : A j <;> simp_all
            rw [this]; exact hu _ _ ih fi
          · have := sub i (by rw [e]; simp [add])
            rw [c] at this; cases this
  · intro ⟨Z, law, single, h⟩
    have u := (union_families F).2 ⟨Z, law, h⟩
    refine ⟨u.1, u.2, fun S fs ne => ?_⟩
    obtain ⟨k, r⟩ := (h S).1 fs
    cases r with
    | stay => exact absurd rfl ne
    | @move k q _ r m =>
      obtain ⟨i, c, same⟩ := single _ _ m.1
      have qi : q i = false := by
        cases a : q i
        · rfl
        · exact absurd (by rw [a, m.2 i a]) c
      refine ⟨q, i, (h q).2 ⟨k, r⟩, qi, funext fun j => ?_⟩
      by_cases e : j = i
      · subst e
        rw [qi] at c
        simp [add]
        cases a : S j
        · exact absurd a c
        · rfl
      · simp [add, e, same j e]

end TakeApart

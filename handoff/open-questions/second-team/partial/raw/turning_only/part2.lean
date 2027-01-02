-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ## Everything right can be played -/

/-- Plates, described by the pairs of angles at which they collide. Exact angles of first contact
are left open. They only have to lie between the pairs of `Core` and a slightly larger set. -/
structure Shapes (C : Circuit) (K : Int) where
  hitA : Nat → Int → Int → Prop
  hitB : Nat → Int → Int → Prop
  hitW : Nat → Int → Int → Prop
  hitR : Nat → Int → Int → Prop
  stopR : Nat → Int → Prop
  stopC : Nat → Int → Prop
  stopL : Int → Prop
  a0 : ∀ j c a, -K ≤ c → a ≤ -(5*K) → hitA j c a
  a1 : ∀ j c a, c ≤ -(5*K) → 5*K ≤ a → hitA j c a
  b0 : ∀ j c b, -K ≤ c → c ≤ K → b ≤ -(5*K) → hitB j c b
  b1 : ∀ j c b, 5*K ≤ c → 5*K ≤ b → hitB j c b
  w0 : ∀ j c w, w ≤ -(5*K) → (c ≤ -K ∨ K ≤ c) → hitW j c w
  w1 : ∀ j c w, 5*K ≤ w → -(5*K) ≤ c → c ≤ 5*K → hitW j c w
  lockX : ∀ k p a, k < C.n → p ≤ K → -K ≤ a → a ≤ K → hitR k p a
  lockY : ∀ k p a, C.n ≤ k → k < 2 * C.n → -K ≤ p → -K ≤ a → a ≤ K → hitR k p a
  mid : ∀ k p a, k < 2 * C.n + C.s → -K ≤ p → p ≤ K → -(5*K) ≤ a → a ≤ 5*K → hitR k p a
  out : ∀ p a, -K ≤ p → p ≤ K → a ≤ 5*K → hitR (2 * C.n + (C.s - 1)) p a
  onlyA : ∀ j c a, hitA j c a → (c < -(4*K) ∧ 4*K < a) ∨ (-(2*K) < c ∧ a < -(4*K))
  onlyB : ∀ j c b, hitB j c b → (-(2*K) < c ∧ c < 2*K ∧ b < -(4*K)) ∨ (4*K < c ∧ 4*K < b)
  onlyW : ∀ j c w, hitW j c w → (4*K < w ∧ -(6*K) < c ∧ c < 6*K) ∨ (w < -(4*K) ∧ c ≠ 0)
  onlyR : ∀ k p a, hitR k p a →
    (-(2*K) < p ∧ p < 2*K ∧ a < 6*K ∧ (-(6*K) < a ∨ k = 2 * C.n + (C.s - 1))) ∨
    (k < C.n ∧ p < 2*K ∧ -(2*K) < a ∧ a < 2*K) ∨
    (C.n ≤ k ∧ k < 2 * C.n ∧ -(2*K) < p ∧ -(2*K) < a ∧ a < 2*K)
  growA : ∀ j c a a', hitA j c a' → (0 ≤ a' ∧ a' ≤ a) ∨ (a ≤ a' ∧ a' ≤ 0) → hitA j c a
  growB : ∀ j c a a', hitB j c a' → (0 ≤ a' ∧ a' ≤ a) ∨ (a ≤ a' ∧ a' ≤ 0) → hitB j c a
  growW : ∀ j c a a', hitW j c a' → (0 ≤ a' ∧ a' ≤ a) ∨ (a ≤ a' ∧ a' ≤ 0) → hitW j c a
  fadeR : ∀ k p a a', k < 2 * C.n → hitR k p a' → (0 ≤ a ∧ a ≤ a') ∨ (a' ≤ a ∧ a ≤ 0) → hitR k p a
  fadeL : ∀ k p p' a, hitR k p' a → (0 ≤ p ∧ p ≤ p') ∨ (p' ≤ p ∧ p ≤ 0) → hitR k p a
  freeR : ∀ k a, stopR k a → a < -(6*K) ∨ 6*K < a
  freeC : ∀ k a, stopC k a → a < -(6*K) ∨ 6*K < a
  freeL : ∀ a, stopL a → a < -(3*K) ∨ 3*K < a
  growR : ∀ k a a', stopR k a' → (0 ≤ a' ∧ a' ≤ a) ∨ (a ≤ a' ∧ a' ≤ 0) → stopR k a
  growC : ∀ k a a', stopC k a' → (0 ≤ a' ∧ a' ≤ a) ∨ (a ≤ a' ∧ a' ≤ 0) → stopC k a
  growL : ∀ a a', stopL a' → (0 ≤ a' ∧ a' ≤ a) ∨ (a ≤ a' ∧ a' ≤ 0) → stopL a

/-- No two plates collide and no shaft is beyond its stops. -/
structure Legal {C : Circuit} {K : Int} (S : Shapes C K) (q : State) : Prop where
  a : ∀ j, j < C.s → ¬ S.hitA j (q.col j) (q.row (C.ina j))
  b : ∀ j, j < C.s → ¬ S.hitB j (q.col j) (q.row (C.inb j))
  w : ∀ j, j < C.s → ¬ S.hitW j (q.col j) (q.row (2 * C.n + j))
  r : ∀ k, k < 2 * C.n + C.s → ¬ S.hitR k q.lever (q.row k)
  sr : ∀ k, k < 2 * C.n + C.s → ¬ S.stopR k (q.row k)
  sc : ∀ j, j < C.s → ¬ S.stopC j (q.col j)
  sl : ¬ S.stopL q.lever

theorem Legal.core {C : Circuit} {K : Int} {S : Shapes C K} {q : State} (h : Legal S q) :
    Core C K q where
  a0 j hj c := h.a j hj (S.a0 _ _ _ c.1 c.2)
  a1 j hj c := h.a j hj (S.a1 _ _ _ c.1 c.2)
  b0 j hj c := h.b j hj (S.b0 _ _ _ c.1 c.2.1 c.2.2)
  b1 j hj c := h.b j hj (S.b1 _ _ _ c.1 c.2)
  w0 j hj c := h.w j hj (S.w0 _ _ _ c.1 c.2)
  w1 j hj c := h.w j hj (S.w1 _ _ _ c.1 c.2.1 c.2.2)
  x i hi c := h.r i (by omega) (S.lockX _ _ _ hi c.1 c.2.1 c.2.2)
  y i hi c := h.r _ (by omega) (S.lockY _ _ _ (by omega) (by omega) c.1 c.2.1 c.2.2)
  mid k hk c := h.r k hk (S.mid _ _ _ hk c.1 c.2.1 c.2.2.1 c.2.2.2)
  out c := h.r _ (by have := C.pos; omega) (S.out _ _ c.1 c.2.1 c.2.2)

/-- All shafts may turn at once, each by at most one unit. -/
def Step {C : Circuit} {K : Int} (S : Shapes C K) (q r : State) : Prop := Legal S r ∧ Near C q r

/-- Only one shaft turns, by at most one unit. -/
def Solo {C : Circuit} {K : Int} (S : Shapes C K) (q r : State) : Prop :=
  Step S q r ∧
  ((∃ k, (∀ k', k' < 2 * C.n + C.s → k' ≠ k → r.row k' = q.row k') ∧
      (∀ j, j < C.s → r.col j = q.col j) ∧ r.lever = q.lever) ∨
   (∃ j, (∀ k', k' < 2 * C.n + C.s → r.row k' = q.row k') ∧
      (∀ j', j' < C.s → j' ≠ j → r.col j' = q.col j') ∧ r.lever = q.lever) ∨
   ((∀ k', k' < 2 * C.n + C.s → r.row k' = q.row k') ∧ (∀ j, j < C.s → r.col j = q.col j)))

theorem Run.append {S : State → State → Prop} {a b : Nat} {q r t : State}
    (h : Run S a q r) (h' : Run S b r t) : Run S (a + b) q t := by
  induction h' with
  | stay => exact h
  | step _ e ih => rw [← Nat.add_assoc]; exact .step (ih h) e

theorem Run.weaken {S T : State → State → Prop} (i : ∀ q r, S q r → T q r) {k : Nat} {q r : State}
    (h : Run S k q r) : Run T k q r := by
  induction h with
  | stay => exact .stay _
  | step _ e ih => exact .step ih (i _ _ e)

def Btw (a b c : Int) : Prop := (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)

def setRow (q : State) (k : Nat) (z : Int) : State :=
  { q with row := fun i => if i = k then z else q.row i }
def setCol (q : State) (k : Nat) (z : Int) : State :=
  { q with col := fun i => if i = k then z else q.col i }
def setLever (q : State) (z : Int) : State := { q with lever := z }

theorem throws_same {q r : State} (h : q.lever = r.lever) : throws q r = 0 := by
  unfold throws; rw [h]; simp

section
variable {C : Circuit} {K : Int} (S : Shapes C K)

theorem slide_row (k : Nat) (q : State) :
    ∀ (d : Nat) (z : Int), (z - q.row k).natAbs = d →
    (∀ x, Btw (q.row k) x z → Legal S (setRow q k x)) → Run (Solo S) 0 q (setRow q k z) := by
  intro d
  induction d with
  | zero =>
    intro z h _
    have : setRow q k z = q := by
      have e : z = q.row k := by omega
      unfold setRow; rw [e]
      have : (fun i => if i = k then q.row k else q.row i) = q.row := by
        funext i; by_cases c : i = k <;> simp [c]
      rw [this]
    rw [this]; exact .stay _
  | succ d ih =>
    intro z h L
    have go : ∀ z', (z' - q.row k).natAbs = d → z - z' ≤ 1 → z' - z ≤ 1 →
        (∀ x, Btw (q.row k) x z' → Btw (q.row k) x z) → Run (Solo S) 0 q (setRow q k z) := by
      intro z' h1 h2 h3 h4
      have R := ih z' h1 (fun x hx => L x (h4 x hx))
      have t : throws (setRow q k z') (setRow q k z) = 0 := throws_same rfl
      have R' := Run.step (S := Solo S) (t := setRow q k z) R
        ⟨⟨L z (by unfold Btw; omega), ?_⟩, .inl ⟨k, ?_, fun _ _ => rfl, rfl⟩⟩
      · rw [t] at R'; exact R'
      · refine ⟨fun i _ => ?_, fun _ _ => ?_, ?_⟩
        · unfold setRow; by_cases c : i = k <;> simp [c] <;> omega
        · unfold setRow; simp; 
        · unfold setRow; simp; 
      · intro i _ c; unfold setRow; simp [c]
    by_cases c : q.row k ≤ z
    · exact go (z - 1) (by omega) (by omega) (by omega) (by unfold Btw; intros; omega)
    · exact go (z + 1) (by omega) (by omega) (by omega) (by unfold Btw; intros; omega)

theorem slide_col (k : Nat) (q : State) :
    ∀ (d : Nat) (z : Int), (z - q.col k).natAbs = d →
    (∀ x, Btw (q.col k) x z → Legal S (setCol q k x)) → Run (Solo S) 0 q (setCol q k z) := by
  intro d
  induction d with
  | zero =>
    intro z h _
    have : setCol q k z = q := by
      have e : z = q.col k := by omega
      unfold setCol; rw [e]
      have : (fun i => if i = k then q.col k else q.col i) = q.col := by
        funext i; by_cases c : i = k <;> simp [c]
      rw [this]
    rw [this]; exact .stay _
  | succ d ih =>
    intro z h L
    have go : ∀ z', (z' - q.col k).natAbs = d → z - z' ≤ 1 → z' - z ≤ 1 →
        (∀ x, Btw (q.col k) x z' → Btw (q.col k) x z) → Run (Solo S) 0 q (setCol q k z) := by
      intro z' h1 h2 h3 h4
      have R := ih z' h1 (fun x hx => L x (h4 x hx))
      have t : throws (setCol q k z') (setCol q k z) = 0 := throws_same rfl
      have R' := Run.step (S := Solo S) (t := setCol q k z) R
        ⟨⟨L z (by unfold Btw; omega), ?_⟩, .inr (.inl ⟨k, fun _ _ => rfl, ?_, rfl⟩)⟩
      · rw [t] at R'; exact R'
      · refine ⟨fun _ _ => ?_, fun i _ => ?_, ?_⟩
        · unfold setCol; simp; 
        · unfold setCol; by_cases c : i = k <;> simp [c] <;> omega
        · unfold setCol; simp; 
      · intro i _ c; unfold setCol; simp [c]
    by_cases c : q.col k ≤ z
    · exact go (z - 1) (by omega) (by omega) (by omega) (by unfold Btw; intros; omega)
    · exact go (z + 1) (by omega) (by omega) (by omega) (by unfold Btw; intros; omega)

theorem slide_lever (q : State) :
    ∀ (d : Nat) (z : Int), (z - q.lever).natAbs = d →
    (∀ x, Btw q.lever x z → Legal S (setLever q x)) →
    Run (Solo S) (if (q.lever ≤ 0 ↔ z ≤ 0) then 0 else 1) q (setLever q z) := by
  intro d
  induction d with
  | zero =>
    intro z h _
    have e : z = q.lever := by omega
    rw [e, if_pos Iff.rfl]; exact .stay _
  | succ d ih =>
    intro z h L
    have go : ∀ z', (z' - q.lever).natAbs = d → z - z' ≤ 1 → z' - z ≤ 1 →
        (∀ x, Btw q.lever x z' → Btw q.lever x z) → Btw q.lever z' z →
        Run (Solo S) (if (q.lever ≤ 0 ↔ z ≤ 0) then 0 else 1) q (setLever q z) := by
      intro z' h1 h2 h3 h4 h5
      have R := ih z' h1 (fun x hx => L x (h4 x hx))
      have R' := Run.step (S := Solo S) (t := setLever q z) R
        ⟨⟨L z (by unfold Btw; omega), ⟨fun _ _ => ?_, fun _ _ => ?_, h2, h3⟩⟩,
          .inr (.inr ⟨fun _ _ => rfl, fun _ _ => rfl⟩)⟩
      · have e : (if (q.lever ≤ 0 ↔ z' ≤ 0) then 0 else 1) + throws (setLever q z') (setLever q z)
            = (if (q.lever ≤ 0 ↔ z ≤ 0) then 0 else 1) := by
          show _ + (if (z' ≤ 0 ↔ z ≤ 0) then 0 else 1) = _
          unfold Btw at h5
          by_cases a : q.lever ≤ 0 <;> by_cases b : z' ≤ 0 <;> by_cases c : z ≤ 0 <;>
            simp [a, b, c] <;> omega
        rw [e] at R'; exact R'
      · unfold setLever; simp; 
      · unfold setLever; simp; 
    by_cases c : q.lever ≤ z
    · exact go (z - 1) (by omega) (by omega) (by omega) (by unfold Btw; intros; omega)
        (by unfold Btw; omega)
    · exact go (z + 1) (by omega) (by omega) (by omega) (by unfold Btw; intros; omega)
        (by unfold Btw; omega)

/-- Every shaft stands between its place in `q` and its place in `t`. -/
def InBox (C : Circuit) (q t r : State) : Prop :=
  (∀ k, k < 2 * C.n + C.s → Btw (q.row k) (r.row k) (t.row k)) ∧
  (∀ j, j < C.s → Btw (q.col j) (r.col j) (t.col j)) ∧ r.lever = q.lever

/-- If nothing collides while all shafts are between two states, one can turn them one by one. -/
theorem box_path {q t : State} (l : t.lever = q.lever) (L : ∀ r, InBox C q t r → Legal S r) :
    Run (Solo S) 0 q t := by
  have rows : ∀ m, m ≤ 2 * C.n + C.s →
      Run (Solo S) 0 q { q with row := fun i => if i < m then t.row i else q.row i } := by
    intro m
    induction m with
    | zero =>
      intro _
      have : ({ q with row := fun i => if i < 0 then t.row i else q.row i } : State) = q := by
        have : (fun i => if i < 0 then t.row i else q.row i) = q.row := by funext i; simp
        rw [this]
      rw [this]; exact .stay _
    | succ m ih =>
      intro hm
      have R := ih (by omega)
      have R' := slide_row S m { q with row := fun i => if i < m then t.row i else q.row i }
        _ (t.row m) rfl (by
          intro x hx
          refine L _ ⟨fun k hk => ?_, fun j hj => ?_, rfl⟩
          · show Btw _ (if k = m then x else if k < m then t.row k else q.row k) _
            by_cases c : k = m
            · rw [if_pos c]; subst c; simpa using hx
            · rw [if_neg c]
              by_cases c' : k < m
              · rw [if_pos c']; unfold Btw; omega
              · rw [if_neg c']; unfold Btw; omega
          · show Btw _ (q.col j) _; unfold Btw; omega)
      have e : setRow { q with row := fun i => if i < m then t.row i else q.row i } m (t.row m) =
          { q with row := fun i => if i < m + 1 then t.row i else q.row i } := by
        unfold setRow
        congr 1
        funext i
        show (if i = m then t.row m else if i < m then t.row i else q.row i) = _
        by_cases c : i = m
        · subst c; rw [if_pos rfl, if_pos (by omega)]
        · rw [if_neg c]
          by_cases c' : i < m
          · rw [if_pos c', if_pos (by omega)]
          · rw [if_neg c', if_neg (by omega)]
      rw [e] at R'
      exact R.append R'
  have cols : ∀ m, m ≤ C.s →
      Run (Solo S) 0 q { q with
        row := fun i => if i < 2 * C.n + C.s then t.row i else q.row i
        col := fun i => if i < m then t.col i else q.col i } := by
    intro m
    induction m with
    | zero =>
      intro _
      have R := rows _ (Nat.le_refl _)
      have : (fun i => if i < 0 then t.col i else q.col i) = q.col := by funext i; simp
      rw [this]; exact R
    | succ m ih =>
      intro hm
      have R := ih (by omega)
      have R' := slide_col S m { q with
          row := fun i => if i < 2 * C.n + C.s then t.row i else q.row i
          col := fun i => if i < m then t.col i else q.col i }
        _ (t.col m) rfl (by
          intro x hx
          refine L _ ⟨fun k hk => ?_, fun k hk => ?_, rfl⟩
          · show Btw _ (if k < 2 * C.n + C.s then t.row k else q.row k) _
            rw [if_pos hk]; unfold Btw; omega
          · show Btw _ (if k = m then x else if k < m then t.col k else q.col k) _
            by_cases c : k = m
            · rw [if_pos c]; subst c; simpa using hx
            · rw [if_neg c]
              by_cases c' : k < m
              · rw [if_pos c']; unfold Btw; omega
              · rw [if_neg c']; unfold Btw; omega)
      have e : setCol { q with
            row := fun i => if i < 2 * C.n + C.s then t.row i else q.row i
            col := fun i => if i < m then t.col i else q.col i } m (t.col m) =
          { q with
            row := fun i => if i < 2 * C.n + C.s then t.row i else q.row i
            col := fun i => if i < m + 1 then t.col i else q.col i } := by
        unfold setCol
        congr 1
        funext i
        show (if i = m then t.col m else if i < m then t.col i else q.col i) = _
        by_cases c : i = m
        · subst c; rw [if_pos rfl, if_pos (by omega)]
        · rw [if_neg c]
          by_cases c' : i < m
          · rw [if_pos c', if_pos (by omega)]
          · rw [if_neg c', if_neg (by omega)]
      rw [e] at R'
      exact R.append R'
  have R := cols _ (Nat.le_refl _)
  have fin : Solo S { q with
        row := fun i => if i < 2 * C.n + C.s then t.row i else q.row i
        col := fun i => if i < C.s then t.col i else q.col i } t := by
    refine ⟨⟨L t ⟨fun _ _ => by unfold Btw; omega, fun _ _ => by unfold Btw; omega, l⟩,
      fun k hk => ?_, fun j hj => ?_, ?_, ?_⟩, .inl ⟨0, fun k hk _ => ?_, fun j hj => ?_, l⟩⟩
    · show t.row k - (if _ then _ else _) ≤ 1 ∧ (if _ then _ else _) - t.row k ≤ 1
      rw [if_pos hk]; omega
    · show t.col j - (if _ then _ else _) ≤ 1 ∧ (if _ then _ else _) - t.col j ≤ 1
      rw [if_pos hj]; omega
    · show t.lever - q.lever ≤ 1; omega
    · show q.lever - t.lever ≤ 1; omega
    · show _ = (if _ then _ else _); rw [if_pos hk]
    · show _ = (if _ then _ else _); rw [if_pos hj]
  have R' := Run.step R fin
  rw [throws_same (by exact l.symm)] at R'
  exact R'

end

-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
A board of turning shafts for every puzzle whose two-way moves are given by a circuit.

Positions are written with n bits. A circuit of s NAND gates reads two positions and says whether one
move joins them, and this relation is symmetric. The board has 2n + 2s + 1 shafts: two registers of n
shafts, one wire shaft and one gate shaft for each gate, and one lever. Angles are whole numbers at
any resolution K. Each rule is about the plates of two shafts at a crossing. The exact angles of first
contact are left open between two bounds (`Shapes`).

What is proved:

* `safe`. Let all shafts turn at once by at most one small step at a time. As long as no two plates
  stand where they must be blocked, the shown positions form a walk in the puzzle, with exactly one
  move for each throw of the lever.
* `rest_path`. Between two rest states with the same locked register there is a motion without a
  collision and without a throw. So the free register can be set at will.
* `cross`. If the circuit accepts the two registers, then one throw leads from rest to rest without a
  collision, one shaft at a time.

What is not proved here. `rest_path` and `cross` are not yet joined into one statement about all plays
in both directions. That real plates have contact angles between the two bounds of `Shapes`, and that
shafts with play on their axles still do, is only a draft in turning_only.md. Lean 4.12, core only.
-/
namespace TurningOnly

/-! ## Circuits -/

structure Circuit where
  n : Nat
  s : Nat
  ina : Nat → Nat
  inb : Nat → Nat
  ha : ∀ j, j < s → ina j < 2 * n + j
  hb : ∀ j, j < s → inb j < 2 * n + j
  pos : 0 < s

def nand (a b : Bool) : Bool := !(a && b)

/-- A position of the puzzle: n bits. -/
abbrev Pos (n : Nat) := Fin n → Bool

/-- The input wires: first the n bits of u, then the n bits of v. -/
def input {n : Nat} (u v : Pos n) (k : Nat) : Bool :=
  if h : k < n then u ⟨k, h⟩ else if h : k - n < n then v ⟨k - n, h⟩ else false

/-- The values of all wires after the first j gates have been computed. -/
def Circuit.eval (C : Circuit) (u v : Pos C.n) : Nat → Nat → Bool
  | 0, k => input u v k
  | j + 1, k => if k = 2 * C.n + j then nand (C.eval u v j (C.ina j)) (C.eval u v j (C.inb j))
      else C.eval u v j k

/-- The answer of the circuit is the value of the last gate. -/
def Circuit.rel (C : Circuit) (u v : Pos C.n) : Prop :=
  C.eval u v C.s (2 * C.n + (C.s - 1)) = true

/-- `f` gives every wire its right value. -/
def Circuit.Right (C : Circuit) (u v : Pos C.n) (f : Nat → Bool) : Prop :=
  (∀ k, k < 2 * C.n → f k = input u v k) ∧
  ∀ j, j < C.s → f (2 * C.n + j) = nand (f (C.ina j)) (f (C.inb j))

theorem Circuit.eval_stable (C : Circuit) (u v : Pos C.n) (k : Nat) :
    ∀ i j, k < 2 * C.n + j → C.eval u v (j + i) k = C.eval u v j k := by
  intro i
  induction i with
  | zero => intro j _; rfl
  | succ i ih =>
    intro j h
    have e : ¬ k = 2 * C.n + (j + i) := by omega
    show (if k = 2 * C.n + (j + i) then _ else C.eval u v (j + i) k) = _
    rw [if_neg e]; exact ih j h

theorem Circuit.eval_right (C : Circuit) (u v : Pos C.n) : C.Right u v (C.eval u v C.s) := by
  refine ⟨fun k h => ?_, fun j h => ?_⟩
  · have := C.eval_stable u v k C.s 0 (by omega)
    rw [Nat.zero_add] at this; rw [this]; rfl
  · have a := C.eval_stable u v (2 * C.n + j) (C.s - (j + 1)) (j + 1) (by omega)
    have b := C.eval_stable u v (C.ina j) (C.s - j) j (C.ha j h)
    have c := C.eval_stable u v (C.inb j) (C.s - j) j (C.hb j h)
    rw [show j + 1 + (C.s - (j + 1)) = C.s by omega] at a
    rw [show j + (C.s - j) = C.s by omega] at b c
    rw [a, b, c]
    show (if 2 * C.n + j = 2 * C.n + j then _ else _) = _
    rw [if_pos rfl]

theorem Circuit.right_unique (C : Circuit) {u v : Pos C.n} {f g : Nat → Bool}
    (hf : C.Right u v f) (hg : C.Right u v g) : ∀ k, k < 2 * C.n + C.s → f k = g k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro h
    by_cases h' : k < 2 * C.n
    · rw [hf.1 k h', hg.1 k h']
    · have e : k = 2 * C.n + (k - 2 * C.n) := by omega
      have l : k - 2 * C.n < C.s := by omega
      have a := C.ha _ l
      have b := C.hb _ l
      rw [e, hf.2 _ l, hg.2 _ l, ih _ (by omega) (by omega), ih _ (by omega) (by omega)]

/-! ## Shafts -/

/-- The angles of all shafts, in units of a small angle. -/
structure State where
  row : Nat → Int
  col : Nat → Int
  lever : Int

/-- The pairs of angles that the plates must block. -/
structure Core (C : Circuit) (K : Int) (q : State) : Prop where
  a0 : ∀ j, j < C.s → ¬ (-K ≤ q.col j ∧ q.row (C.ina j) ≤ -(5*K))
  a1 : ∀ j, j < C.s → ¬ (q.col j ≤ -(5*K) ∧ 5*K ≤ q.row (C.ina j))
  b0 : ∀ j, j < C.s → ¬ (-K ≤ q.col j ∧ q.col j ≤ K ∧ q.row (C.inb j) ≤ -(5*K))
  b1 : ∀ j, j < C.s → ¬ (5*K ≤ q.col j ∧ 5*K ≤ q.row (C.inb j))
  w0 : ∀ j, j < C.s → ¬ (q.row (2 * C.n + j) ≤ -(5*K) ∧ (q.col j ≤ -K ∨ K ≤ q.col j))
  w1 : ∀ j, j < C.s → ¬ (5*K ≤ q.row (2 * C.n + j) ∧ -(5*K) ≤ q.col j ∧ q.col j ≤ 5*K)
  x : ∀ i, i < C.n → ¬ (q.lever ≤ K ∧ -K ≤ q.row i ∧ q.row i ≤ K)
  y : ∀ i, i < C.n → ¬ (-K ≤ q.lever ∧ -K ≤ q.row (C.n + i) ∧ q.row (C.n + i) ≤ K)
  mid : ∀ k, k < 2 * C.n + C.s → ¬ (-K ≤ q.lever ∧ q.lever ≤ K ∧ -(5*K) ≤ q.row k ∧ q.row k ≤ 5*K)
  out : ¬ (-K ≤ q.lever ∧ q.lever ≤ K ∧ q.row (2 * C.n + (C.s - 1)) ≤ 5*K)

/-- The value that a shaft shows. -/
def bit (z : Int) : Bool := decide (0 ≤ z)

def regX (C : Circuit) (q : State) : Pos C.n := fun i => bit (q.row i.1)
def regY (C : Circuit) (q : State) : Pos C.n := fun i => bit (q.row (C.n + i.1))

/-- The position shown: the register that the lever points to. -/
def shown (C : Circuit) (q : State) : Pos C.n := if q.lever ≤ 0 then regX C q else regY C q

/-- One throw of the lever is a change of the side that it points to. -/
def throws (q r : State) : Nat := if (q.lever ≤ 0 ↔ r.lever ≤ 0) then 0 else 1

/-- Every shaft turns by at most one unit. All may turn at the same time. -/
def Near (C : Circuit) (q r : State) : Prop :=
  (∀ k, k < 2 * C.n + C.s → r.row k - q.row k ≤ 1 ∧ q.row k - r.row k ≤ 1) ∧
  (∀ j, j < C.s → r.col j - q.col j ≤ 1 ∧ q.col j - r.col j ≤ 1) ∧
  r.lever - q.lever ≤ 1 ∧ q.lever - r.lever ≤ 1

/-- Motions with the number of throws of the lever. -/
inductive Run (S : State → State → Prop) : Nat → State → State → Prop
  | stay (q) : Run S 0 q q
  | step {k q r t} : Run S k q r → S r t → Run S (k + throws r t) q t

/-- Walks in the puzzle with the number of moves. -/
inductive Walk {P : Type} (M : P → P → Prop) : Nat → P → P → Prop
  | stay (p) : Walk M 0 p p
  | move {k p q r} : Walk M k p q → M q r → Walk M (k + 1) p r

/-! ## Nothing wrong can be played -/

theorem middle_right {C : Circuit} {K : Int} (_ : 1 ≤ K) {q : State} (h : Core C K q)
    (l : -K ≤ q.lever) (l' : q.lever ≤ K) : C.rel (regX C q) (regY C q) := by
  have act : ∀ k, k < 2 * C.n + C.s → q.row k < -(5*K) ∨ 5*K < q.row k := by
    intro k hk; have := h.mid k hk; omega
  have R : C.Right (regX C q) (regY C q) (fun k => bit (q.row k)) := by
    refine ⟨fun k hk => ?_, fun j hj => ?_⟩
    · show bit (q.row k) = input _ _ k
      unfold input
      by_cases c : k < C.n
      · rw [dif_pos c]; rfl
      · rw [dif_neg c, dif_pos (show k - C.n < C.n by omega)]
        show _ = bit (q.row (C.n + (k - C.n)))
        rw [show C.n + (k - C.n) = k by omega]
    · have a := act (C.ina j) (by have := C.ha j hj; omega)
      have b := act (C.inb j) (by have := C.hb j hj; omega)
      have w := act (2 * C.n + j) (by omega)
      have a0 := h.a0 j hj
      have a1 := h.a1 j hj
      have b0 := h.b0 j hj
      have b1 := h.b1 j hj
      have w0 := h.w0 j hj
      have w1 := h.w1 j hj
      show bit _ = nand (bit _) (bit _)
      generalize q.row (C.ina j) = A at *
      generalize q.row (C.inb j) = B at *
      generalize q.row (2 * C.n + j) = W at *
      generalize q.col j = c at *
      unfold bit nand
      by_cases hA : 0 ≤ A <;> by_cases hB : 0 ≤ B <;> by_cases hW : 0 ≤ W <;>
        simp [hA, hB, hW] <;> omega
  have last : C.s - 1 < C.s := by have := C.pos; omega
  have e := C.right_unique R (C.eval_right (regX C q) (regY C q)) (2 * C.n + (C.s - 1)) (by omega)
  unfold Circuit.rel
  rw [← e]
  have := h.out
  show bit _ = true
  unfold bit
  have : 0 ≤ q.row (2 * C.n + (C.s - 1)) := by omega
  simp [this]

theorem keep_x {C : Circuit} {K : Int} (hK : 1 ≤ K) {q r : State} (h' : Core C K r)
    (n : Near C q r) (l' : r.lever ≤ K) : regX C q = regX C r := by
  funext i
  have b := h'.x i.1 i.2
  have c := n.1 i.1 (by have := i.2; omega)
  show bit _ = bit _
  unfold bit
  by_cases p : 0 ≤ q.row i.1 <;> by_cases p' : 0 ≤ r.row i.1 <;> simp [p, p'] <;> omega

theorem keep_y {C : Circuit} {K : Int} (hK : 1 ≤ K) {q r : State} (h' : Core C K r)
    (n : Near C q r) (l' : -K ≤ r.lever) : regY C q = regY C r := by
  funext i
  have b := h'.y i.1 i.2
  have c := n.1 (C.n + i.1) (by have := i.2; omega)
  show bit _ = bit _
  unfold bit
  by_cases p : 0 ≤ q.row (C.n + i.1) <;> by_cases p' : 0 ≤ r.row (C.n + i.1) <;>
    simp [p, p'] <;> omega

theorem one_step {C : Circuit} {K : Int} (hK : 1 ≤ K) {M : Pos C.n → Pos C.n → Prop}
    (hM : ∀ u v, M u v ↔ C.rel u v) (sym : ∀ u v, M u v → M v u)
    {q r : State} (h : Core C K q) (h' : Core C K r) (n : Near C q r) :
    (throws q r = 0 ∧ shown C q = shown C r) ∨ (throws q r = 1 ∧ M (shown C q) (shown C r)) := by
  have l := n.2.2
  unfold throws shown
  by_cases a : q.lever ≤ 0 <;> by_cases b : r.lever ≤ 0
  · left; simp only [a, b, if_true]
    exact ⟨by simp, keep_x hK h' n (by omega)⟩
  · right; simp only [a, b, if_true, if_false]
    refine ⟨by simp, (hM _ _).2 ?_⟩
    rw [← keep_y hK h' n (by omega)]
    exact middle_right hK h (by omega) (by omega)
  · right; simp only [a, b, if_true, if_false]
    refine ⟨by simp, sym _ _ ((hM _ _).2 ?_)⟩
    rw [← keep_x hK h' n (by omega)]
    exact middle_right hK h (by omega) (by omega)
  · left; simp only [a, b, if_false]
    exact ⟨by simp, keep_y hK h' n (by omega)⟩

/-- **Safe.** Whatever the shafts do, as long as no pair of plates stands where it must be
blocked, the shown positions form a walk in the puzzle with one move for each throw. -/
theorem safe {C : Circuit} {K : Int} (hK : 1 ≤ K) {M : Pos C.n → Pos C.n → Prop}
    (hM : ∀ u v, M u v ↔ C.rel u v) (sym : ∀ u v, M u v → M v u) {k : Nat} {q r : State}
    (h : Core C K q) (R : Run (fun a b => Core C K b ∧ Near C a b) k q r) :
    Core C K r ∧ Walk M k (shown C q) (shown C r) := by
  induction R with
  | stay => exact ⟨h, .stay _⟩
  | step _ e ih =>
    obtain ⟨c, w⟩ := ih h
    refine ⟨e.1, ?_⟩
    rcases one_step hK hM sym c e.1 e.2 with ⟨t, p⟩ | ⟨t, p⟩
    · rw [t]; rw [← p]; exact w
    · rw [t]; exact .move w p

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

section
variable {C : Circuit} {K : Int} (S : Shapes C K)

/-- No plate collides while all row shafts are idle and the locked register stands away from its
crossing. -/
theorem idle_legal (hK : 1 ≤ K) {r : State} (sl : ¬ S.stopL r.lever)
    (p : r.lever ≤ -(2*K) ∨ 2*K ≤ r.lever)
    (h : ∀ k, k < 2 * C.n + C.s → -(3*K) ≤ r.row k ∧ r.row k ≤ 3*K)
    (x : r.lever ≤ 0 → ∀ k, k < C.n → r.row k ≤ -(2*K) ∨ 2*K ≤ r.row k)
    (y : 0 < r.lever → ∀ k, C.n ≤ k → k < 2 * C.n → r.row k ≤ -(2*K) ∨ 2*K ≤ r.row k)
    (sc : ∀ j, j < C.s → ¬ S.stopC j (r.col j)) : Legal S r where
  a j hj c := by have := h _ (show C.ina j < _ by have := C.ha j hj; omega); have := S.onlyA _ _ _ c; omega
  b j hj c := by have := h _ (show C.inb j < _ by have := C.hb j hj; omega); have := S.onlyB _ _ _ c; omega
  w j hj c := by have := h (2 * C.n + j) (by omega); have := S.onlyW _ _ _ c; omega
  r k hk c := by
    have := S.onlyR _ _ _ c
    have := h k hk
    by_cases l : r.lever ≤ 0
    · by_cases e : k < C.n
      · have := x l k e; omega
      · omega
    · by_cases e : k < C.n
      · omega
      · by_cases e' : k < 2 * C.n
        · have := y (by omega) k (by omega) e'; omega
        · omega
  sr k hk c := by have := h k hk; have := S.freeR _ _ c; omega
  sc := sc
  sl := sl

/-- Every row shaft is idle or stands on the side of its value, and every gate shaft is between its
waiting place and its row. -/
structure Good (C : Circuit) (K p : Int) (f : Nat → Bool) (r : State) : Prop where
  lever : r.lever = p
  reg : ∀ k, k < 2 * C.n →
    (f k = true ∧ 3*K ≤ r.row k ∧ r.row k ≤ 6*K) ∨ (f k = false ∧ -(6*K) ≤ r.row k ∧ r.row k ≤ -(3*K))
  wire : ∀ j, j < C.s → (f (2 * C.n + j) = true ∧ 0 ≤ r.row (2 * C.n + j) ∧ r.row (2 * C.n + j) ≤ 6*K) ∨
    (f (2 * C.n + j) = false ∧ -(6*K) ≤ r.row (2 * C.n + j) ∧ r.row (2 * C.n + j) ≤ 0)
  col : ∀ j, j < C.s →
    (f (C.ina j) = true ∧ f (C.inb j) = true ∧ 0 ≤ r.col j ∧ r.col j ≤ 3*K) ∨
    (f (C.ina j) = true ∧ f (C.inb j) = false ∧ 3*K ≤ r.col j ∧ r.col j ≤ 6*K) ∨
    (f (C.ina j) = false ∧ -(6*K) ≤ r.col j ∧ r.col j ≤ -(3*K))
  tied : ∀ j, j < C.s → r.row (2 * C.n + j) = 0 ∨
    (f (C.ina j) = true ∧ f (C.inb j) = true ∧ r.col j = 0) ∨
    (f (C.ina j) = true ∧ f (C.inb j) = false ∧ r.col j = 6*K) ∨
    (f (C.ina j) = false ∧ r.col j = -(6*K))

theorem Good.sign {C : Circuit} {K p : Int} {f : Nat → Bool} {r : State} (hK : 1 ≤ K)
    (g : Good C K p f r) (k : Nat) (hk : k < 2 * C.n + C.s) :
    (f k = true ∧ 0 ≤ r.row k ∧ r.row k ≤ 6*K) ∨ (f k = false ∧ -(6*K) ≤ r.row k ∧ r.row k ≤ 0) := by
  by_cases c : k < 2 * C.n
  · rcases g.reg k c with ⟨a, b, d⟩ | ⟨a, b, d⟩
    · exact .inl ⟨a, by omega, d⟩
    · exact .inr ⟨a, b, by omega⟩
  · have := g.wire (k - 2 * C.n) (by omega)
    rwa [show 2 * C.n + (k - 2 * C.n) = k by omega] at this

theorem good_legal (hK : 1 ≤ K) {u v : Pos C.n} {f : Nat → Bool} (R : C.Right u v f) {p : Int}
    (hp : p = -(3*K) ∨ p = 3*K) {r : State} (g : Good C K p f r) : Legal S r where
  a j hj c := by
    have a := g.sign hK _ (show C.ina j < _ by have := C.ha j hj; omega)
    have c := S.onlyA _ _ _ c
    rcases g.col j hj with e | e | e <;> rw [e.1] at a <;> simp at a <;> omega
  b j hj c := by
    have b := g.sign hK _ (show C.inb j < _ by have := C.hb j hj; omega)
    have c := S.onlyB _ _ _ c
    rcases g.col j hj with e | e | e
    · rw [e.2.1] at b; simp at b; omega
    · rw [e.2.1] at b; simp at b; omega
    · omega
  w j hj c := by
    have w := g.wire j hj
    have c := S.onlyW _ _ _ c
    have v := R.2 j hj
    rcases g.tied j hj with e | e | e | e
    · omega
    · rw [v, e.1, e.2.1] at w; simp [nand] at w; omega
    · rw [v, e.1, e.2.1] at w; simp [nand] at w; omega
    · rw [v, e.1] at w; simp [nand] at w; omega
  r k hk c := by
    have c := S.onlyR _ _ _ c
    rw [g.lever] at c
    by_cases e : k < 2 * C.n
    · have := g.reg k e; omega
    · omega
  sr k hk c := by have := g.sign hK k hk; have := S.freeR _ _ c; omega
  sc j hj c := by have := g.col j hj; have := S.freeC _ _ c; omega
  sl c := by have := S.freeL _ c; have := g.lever; omega

/-- A rest state: the lever at one of its ends, the registers idle, the wires idle. -/
structure Rest (C : Circuit) (K p : Int) (r : State) : Prop where
  lever : r.lever = p
  reg : ∀ k, k < 2 * C.n → r.row k = 3*K ∨ r.row k = -(3*K)
  wire : ∀ k, 2 * C.n ≤ k → k < 2 * C.n + C.s → r.row k = 0
  col : ∀ j, j < C.s → -(6*K) ≤ r.col j ∧ r.col j ≤ 6*K

theorem rest_legal (hK : 1 ≤ K) {p : Int} (hp : p = -(3*K) ∨ p = 3*K) {r : State}
    (h : Rest C K p r) : Legal S r := by
  have l := h.lever
  refine idle_legal S hK (fun c => ?_) (by omega) (fun k hk => ?_) (fun _ k hk => ?_)
    (fun _ k _ hk => ?_) (fun j hj c => ?_)
  · have := S.freeL _ c; omega
  · by_cases c : k < 2 * C.n
    · have := h.reg k c; omega
    · have := h.wire k (by omega) hk; omega
  · have := h.reg k (by omega); omega
  · have := h.reg k hk; omega
  · have := S.freeC _ _ c; have := h.col j hj; omega

/-- Between two rest states with the same locked register nothing collides. -/
theorem rest_path (hK : 1 ≤ K) {p : Int} (hp : p = -(3*K) ∨ p = 3*K) {q t : State}
    (h : Rest C K p q) (h' : Rest C K p t)
    (x : p ≤ 0 → ∀ k, k < C.n → t.row k = q.row k)
    (y : 0 < p → ∀ k, C.n ≤ k → k < 2 * C.n → t.row k = q.row k) : Run (Solo S) 0 q t := by
  refine box_path S (by rw [h.lever, h'.lever]) (fun r b => ?_)
  have l : r.lever = p := by rw [b.2.2, h.lever]
  refine idle_legal S hK (fun c => ?_) (by omega) (fun k hk => ?_) (fun e k hk => ?_)
    (fun e k hk' hk => ?_) (fun j hj c => ?_)
  · have := S.freeL _ c; omega
  · have := b.1 k hk; unfold Btw at this
    by_cases c : k < 2 * C.n
    · have := h.reg k c; have := h'.reg k c; omega
    · have := h.wire k (by omega) hk; have := h'.wire k (by omega) hk; omega
  · have := b.1 k (by omega); unfold Btw at this
    have := x (by omega) k hk; have := h.reg k (by omega); omega
  · have := b.1 k (by omega); unfold Btw at this
    have := y (by omega) k hk' hk; have := h.reg k (by omega); omega
  · have := b.2.1 j hj; unfold Btw at this
    have := S.freeC _ _ c; have := h.col j hj; have := h'.col j hj; omega

/-- One throw of the lever, from rest to rest, for two registers that the circuit accepts. -/
theorem cross (hK : 1 ≤ K) {u v : Pos C.n} {f : Nat → Bool} (R : C.Right u v f)
    (o : f (2 * C.n + (C.s - 1)) = true) {p : Int} (hp : p = -(3*K) ∨ p = 3*K) {q : State}
    (h : Rest C K p q)
    (z : ∀ k, k < 2 * C.n → (f k = true ∧ q.row k = 3*K) ∨ (f k = false ∧ q.row k = -(3*K))) :
    ∃ t, Rest C K (-p) t ∧ (∀ k, k < 2 * C.n → t.row k = q.row k) ∧ Run (Solo S) 1 q t := by
  let pre : Nat → Int := fun j => if f (C.ina j) then 3*K else -(3*K)
  let tgt : Nat → Int := fun j => if f (C.ina j) then (if f (C.inb j) then 0 else 6*K) else -(6*K)
  let act : Nat → Int := fun k => if f k then 6*K else -(6*K)
  let s1 : State := ⟨q.row, pre, p⟩
  let s2 : State := ⟨fun k => if k < 2 * C.n then act k else 0, tgt, p⟩
  let s3 : State := ⟨act, tgt, p⟩
  let s4 : State := ⟨act, tgt, -p⟩
  let s5 : State := ⟨fun k => if k < 2 * C.n then act k else 0, tgt, -p⟩
  let s6 : State := ⟨q.row, tgt, -p⟩
  have pos := C.pos
  have q0 : ∀ j, j < C.s → q.row (2 * C.n + j) = 0 := fun j hj => h.wire _ (by omega) (by omega)
  have npre : ∀ j, (f (C.ina j) = true ∧ pre j = 3*K) ∨ (f (C.ina j) = false ∧ pre j = -(3*K)) := by
    intro j; show _ ∨ _ ∧ (if _ then _ else _) = _
    cases e : f (C.ina j) <;> simp [pre, e]
  have ntgt : ∀ j, (f (C.ina j) = true ∧ f (C.inb j) = true ∧ tgt j = 0) ∨
      (f (C.ina j) = true ∧ f (C.inb j) = false ∧ tgt j = 6*K) ∨
      (f (C.ina j) = false ∧ tgt j = -(6*K)) := by
    intro j; cases e : f (C.ina j) <;> cases e' : f (C.inb j) <;> simp [tgt, e, e']
  have nact : ∀ k, (f k = true ∧ act k = 6*K) ∨ (f k = false ∧ act k = -(6*K)) := by
    intro k; cases e : f k <;> simp [act, e]
  have mreg : ∀ k, k < 2 * C.n → s2.row k = act k := fun k hk => by show (if _ then _ else _) = _; rw [if_pos hk]
  have mwire : ∀ j, s2.row (2 * C.n + j) = 0 := fun j => by
    show (if _ then _ else _) = _; rw [if_neg (by omega)]
  -- a state between two good looking states
  have G : ∀ (p' : Int) (r : State), r.lever = p' →
      (∀ k, k < 2 * C.n → Btw (q.row k) (r.row k) (act k)) →
      (∀ j, j < C.s → Btw 0 (r.row (2 * C.n + j)) (act (2 * C.n + j))) →
      (∀ j, j < C.s → Btw (pre j) (r.col j) (tgt j)) →
      (∀ j, j < C.s → r.row (2 * C.n + j) = 0 ∨ r.col j = tgt j) → Good C K p' f r := by
    intro p' r l a b c d
    refine ⟨l, fun k hk => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · have := a k hk; unfold Btw at this
      rcases z k hk with e | e <;> rcases nact k with e' | e' <;> simp [e.1] at e' ⊢ <;> omega
    · have := b j hj; unfold Btw at this
      rcases nact (2 * C.n + j) with e' | e' <;> simp [e'.1] <;> omega
    · have := c j hj; unfold Btw at this
      rcases npre j with e | e <;> rcases ntgt j with e' | e' | e' <;> simp [e.1] at e' ⊢
      · simp [e'.1]; omega
      · simp [e'.1]; omega
      · omega
    · rcases d j hj with e | e
      · exact .inl e
      · right; rw [e]; exact ntgt j
  have r1 : Rest C K p s1 := ⟨rfl, h.reg, h.wire, fun j _ => by
    show _ ≤ pre j ∧ pre j ≤ _; have := npre j; omega⟩
  have P1 : Run (Solo S) 0 q s1 := rest_path S hK hp h r1 (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  have P2 : Run (Solo S) 0 s1 s2 := box_path S rfl (fun r b => good_legal S hK R hp (G p r b.2.2
    (fun k hk => by have := b.1 k (by omega); rw [mreg k hk] at this; exact this)
    (fun j hj => by
      have := b.1 (2 * C.n + j) (by omega); rw [mwire j] at this
      have e : s1.row (2 * C.n + j) = 0 := q0 j hj
      rw [e] at this; unfold Btw at this ⊢; omega)
    b.2.1
    (fun j hj => by
      have := b.1 (2 * C.n + j) (by omega); rw [mwire j] at this
      have e : s1.row (2 * C.n + j) = 0 := q0 j hj
      rw [e] at this; unfold Btw at this; omega)))
  have G3 : ∀ (p' : Int) (r : State), r.lever = p' →
      (∀ k, k < 2 * C.n → r.row k = act k) →
      (∀ j, j < C.s → Btw 0 (r.row (2 * C.n + j)) (act (2 * C.n + j))) →
      (∀ j, j < C.s → r.col j = tgt j) → Good C K p' f r := by
    intro p' r l a b c
    exact G p' r l (fun k hk => by rw [a k hk]; unfold Btw; omega) b
      (fun j hj => by rw [c j hj]; unfold Btw; omega) (fun j hj => .inr (c j hj))
  have P3 : Run (Solo S) 0 s2 s3 := box_path S rfl (fun r b => good_legal S hK R hp (G3 p r b.2.2
    (fun k hk => by
      have := b.1 k (by omega); rw [mreg k hk] at this
      have e : s3.row k = act k := rfl
      rw [e] at this; unfold Btw at this; omega)
    (fun j hj => by
      have := b.1 (2 * C.n + j) (by omega); rw [mwire j] at this; exact this)
    (fun j hj => by
      have := b.2.1 j hj
      have e : s2.col j = tgt j := rfl
      have e' : s3.col j = tgt j := rfl
      rw [e] at this; (try rw [e'] at this); unfold Btw at this; omega)))
  have P4 : Run (Solo S) 1 s3 s4 := by
    have W := slide_lever S s3 _ (-p) rfl (fun x hx => by
      have hx : Btw p x (-p) := hx
      unfold Btw at hx
      have g := good_legal S hK R hp (G3 p s3 rfl (fun _ _ => rfl)
        (fun j _ => by show Btw 0 (act _) (act _); have := nact (2 * C.n + j); unfold Btw; omega)
        (fun _ _ => rfl))
      refine ⟨g.a, g.b, g.w, fun k _ c => ?_, g.sr, g.sc, fun c => ?_⟩
      · have c : S.hitR k x (act k) := c
        have c := S.onlyR _ _ _ c
        rcases nact k with e | e
        · omega
        · by_cases l : k = 2 * C.n + (C.s - 1)
          · rw [l, o] at e; simp at e
          · omega
      · have c : S.stopL x := c
        have := S.freeL _ c; omega)
    have e : (if (s3.lever ≤ 0 ↔ -p ≤ 0) then 0 else 1) = 1 := by
      show (if (p ≤ 0 ↔ -p ≤ 0) then 0 else 1) = 1
      rw [if_neg (by omega)]
    rw [e] at W; exact W
  have P5 : Run (Solo S) 0 s4 s5 := box_path S rfl (fun r b => good_legal S hK R
    (show -p = -(3*K) ∨ -p = 3*K by omega) (G3 (-p) r b.2.2
    (fun k hk => by
      have := b.1 k (by omega)
      have e : s4.row k = act k := rfl
      have e' : s5.row k = act k := mreg k hk
      rw [e, e'] at this; unfold Btw at this; omega)
    (fun j hj => by
      have := b.1 (2 * C.n + j) (by omega)
      have e' : s5.row (2 * C.n + j) = 0 := mwire j
      rw [e'] at this
      have e : s4.row (2 * C.n + j) = act (2 * C.n + j) := rfl
      rw [e] at this; unfold Btw at this ⊢; omega)
    (fun j hj => by
      have := b.2.1 j hj
      have e : s4.col j = tgt j := rfl
      have e' : s5.col j = tgt j := rfl
      rw [e] at this; (try rw [e'] at this); unfold Btw at this; omega)))
  have P6 : Run (Solo S) 0 s5 s6 := box_path S rfl (fun r b => good_legal S hK R
    (show -p = -(3*K) ∨ -p = 3*K by omega) (G (-p) r b.2.2
    (fun k hk => by
      have := b.1 k (by omega)
      have e : s5.row k = act k := mreg k hk
      have e' : s6.row k = q.row k := rfl
      rw [e, e'] at this; unfold Btw at this ⊢; omega)
    (fun j hj => by
      have := b.1 (2 * C.n + j) (by omega)
      have e : s5.row (2 * C.n + j) = 0 := mwire j
      have e' : s6.row (2 * C.n + j) = 0 := q0 j hj
      rw [e, e'] at this; have := nact (2 * C.n + j); unfold Btw at *; omega)
    (fun j hj => by
      have := b.2.1 j hj
      have e : s5.col j = tgt j := rfl
      have e' : s6.col j = tgt j := rfl
      rw [e] at this; (try rw [e'] at this); unfold Btw at this ⊢; omega)
    (fun j hj => by
      have := b.1 (2 * C.n + j) (by omega)
      have e : s5.row (2 * C.n + j) = 0 := mwire j
      have e' : s6.row (2 * C.n + j) = 0 := q0 j hj
      rw [e, e'] at this; unfold Btw at this; omega)))
  exact ⟨s6, ⟨rfl, h.reg, h.wire, fun j _ => by
    show _ ≤ tgt j ∧ tgt j ≤ _; have := ntgt j; omega⟩, fun _ _ => rfl,
    ((((P1.append P2).append P3).append P4).append P5).append P6⟩

end

end TurningOnly

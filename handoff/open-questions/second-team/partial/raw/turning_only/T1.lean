-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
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

end TurningOnly

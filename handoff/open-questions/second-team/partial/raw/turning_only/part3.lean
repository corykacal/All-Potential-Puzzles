-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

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
      rw [e, e'] at this; unfold Btw at this; omega)))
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
      · have := S.freeL _ c; omega)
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
      rw [e, e'] at this; unfold Btw at this; omega)))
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
      rw [e, e'] at this; unfold Btw at this ⊢; omega)
    (fun j hj => by
      have := b.1 (2 * C.n + j) (by omega)
      have e : s5.row (2 * C.n + j) = 0 := mwire j
      have e' : s6.row (2 * C.n + j) = 0 := q0 j hj
      rw [e, e'] at this; unfold Btw at this; omega)))
  exact ⟨s6, ⟨rfl, h.reg, h.wire, fun j _ => by
    show _ ≤ tgt j ∧ tgt j ≤ _; have := ntgt j; omega⟩, fun _ _ => rfl,
    ((((P1.append P2).append P3).append P4).append P5).append P6⟩

end

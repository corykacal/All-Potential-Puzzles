-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ### What the rules say -/

theorem holds_two {I : Type} {a b : I × Bool} {s : I → Bool} :
    Holds [a, b] s ↔ s a.1 = a.2 ∨ s b.1 = b.2 := by
  constructor
  · rintro ⟨l, hl, e⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact .inl e
    · exact .inr e
  · rintro (e | e)
    · exact ⟨a, by simp, e⟩
    · exact ⟨b, by simp, e⟩

theorem holds_three {I : Type} {a b c : I × Bool} {s : I → Bool} :
    Holds [a, b, c] s ↔ s a.1 = a.2 ∨ s b.1 = b.2 ∨ s c.1 = c.2 := by
  constructor
  · rintro ⟨l, hl, e⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  · rintro (e | e | e)
    · exact ⟨a, by simp, e⟩
    · exact ⟨b, by simp, e⟩
    · exact ⟨c, by simp, e⟩

/-- What the third plate of a rule of the third kind says. -/
def Told (X F : Nat → Bool) : Nat → Prop
  | 0 => X 0 = false
  | j + 1 => F j = true

/-- The rules in terms of numbers: `X` lists the rings, `A` the latches and `F` the flags. -/
structure Legal (n : Nat) (X A F : Nat → Bool) : Prop where
  hold : ∀ j, j + 1 < n → X (j + 1) = true → A j = true
  prev : ∀ j, j + 1 < n → A j = true → X (j + 1) = false → X j = true
  rest : ∀ j, j + 2 < n → A (j + 1) = true → X (j + 2) = false → Told X F j
  top : ∀ j, j + 3 < n → F j = true → X (j + 1) = false
  down : ∀ j, j + 3 < n → F j = true → Told X F j

/-- `X`, `A` and `F` list the places of the plates. -/
structure Names {n : Nat} (x : Fin n → Bool) (h : Helper n → Bool) (X A F : Nat → Bool) :
    Prop where
  ring : ∀ i, x i = X i.1
  latch : ∀ j, h (.inl j) = A j.1
  flag : ∀ j, h (.inr j) = F j.1

variable {n : Nat} {x y z : Fin n → Bool} {h g : Helper n → Bool} {X Y A B F G : Nat → Bool}

theorem join_ring (N : Names x h X A F) (i : Nat) (hi : i < n) (b : Bool) :
    join x h (ring i hi b).1 = X i := N.ring ⟨i, hi⟩

theorem join_latch (N : Names x h X A F) (j : Nat) (hj : j + 1 < n) (b : Bool) :
    join x h (latch j hj b).1 = A j := N.latch ⟨j, by omega⟩

theorem join_flag (N : Names x h X A F) (j : Nat) (hj : j + 3 < n) (b : Bool) :
    join x h (flag j hj b).1 = F j := N.flag ⟨j, by omega⟩

theorem join_clear (N : Names x h X A F) : ∀ (j : Nat) (hj : j + 2 < n),
    join x h (clear j hj).1 = (clear j hj).2 ↔ Told X F j
  | 0, _ => by rw [show clear 0 _ = ring 0 _ false from rfl, join_ring N]; exact Iff.rfl
  | j + 1, _ => by rw [show clear (j + 1) _ = flag j (by omega) true from rfl, join_flag N]; exact Iff.rfl

theorem or_imp {a b : Bool} {P : Prop} : (a = false ∨ b = true ∨ P) ↔ (a = true → b = false → P) := by
  cases a <;> cases b <;> simp

theorem or_imp_two {a : Bool} {P : Prop} : (a = false ∨ P) ↔ (a = true → P) := by
  cases a <;> simp

/-- The list of rules says exactly what `Legal` says. -/
theorem written_iff (N : Names x h X A F) : Written (rules n) x h ↔ Legal n X A F := by
  have mem : ∀ c, c ∈ rules n ↔
      (∃ j : Nat, ∃ hj : j + 1 < n, c = [ring (j + 1) hj false, latch j hj true]) ∨
      (∃ j : Nat, ∃ hj : j + 1 < n,
        c = [latch j hj false, ring (j + 1) hj true, ring j (by omega) true]) ∨
      (∃ j : Nat, ∃ hj : j + 2 < n,
        c = [latch (j + 1) hj false, ring (j + 2) hj true, clear j hj]) ∨
      (∃ j : Nat, ∃ hj : j + 3 < n, c = [flag j hj false, ring (j + 1) (by omega) false]) ∨
      (∃ j : Nat, ∃ hj : j + 3 < n, c = [flag j hj false, clear j (by omega)]) := by
    intro c
    simp only [rules, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨j, _, e⟩ | ⟨j, _, e⟩ | ⟨j, _, e⟩ | ⟨j, _, e⟩ | ⟨j, _, e⟩)
      · exact .inl ⟨j.1, by omega, e.symm⟩
      · exact .inr (.inl ⟨j.1, by omega, e.symm⟩)
      · exact .inr (.inr (.inl ⟨j.1, by omega, e.symm⟩))
      · exact .inr (.inr (.inr (.inl ⟨j.1, by omega, e.symm⟩)))
      · exact .inr (.inr (.inr (.inr ⟨j.1, by omega, e.symm⟩)))
    · rintro (⟨j, hj, e⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩)
      · exact .inl ⟨⟨j, by omega⟩, fins_complete _ _, e.symm⟩
      · exact .inr (.inl ⟨⟨j, by omega⟩, fins_complete _ _, e.symm⟩)
      · exact .inr (.inr (.inl ⟨⟨j, by omega⟩, fins_complete _ _, e.symm⟩))
      · exact .inr (.inr (.inr (.inl ⟨⟨j, by omega⟩, fins_complete _ _, e.symm⟩)))
      · exact .inr (.inr (.inr (.inr ⟨⟨j, by omega⟩, fins_complete _ _, e.symm⟩)))
  constructor
  · intro w
    constructor
    · intro j hj
      have := holds_two.mp (w _ ((mem _).mpr (.inl ⟨j, hj, rfl⟩)))
      rw [join_ring N, join_latch N] at this
      exact or_imp_two.mp this
    · intro j hj
      have := holds_three.mp (w _ ((mem _).mpr (.inr (.inl ⟨j, hj, rfl⟩))))
      rw [join_ring N, join_latch N, join_ring N] at this
      exact or_imp.mp this
    · intro j hj
      have := holds_three.mp (w _ ((mem _).mpr (.inr (.inr (.inl ⟨j, hj, rfl⟩)))))
      rw [join_ring N, join_latch N, join_clear N] at this
      exact or_imp.mp this
    · intro j hj
      have := holds_two.mp (w _ ((mem _).mpr (.inr (.inr (.inr (.inl ⟨j, hj, rfl⟩))))))
      rw [join_ring N, join_flag N] at this
      exact or_imp_two.mp this
    · intro j hj
      have := holds_two.mp (w _ ((mem _).mpr (.inr (.inr (.inr (.inr ⟨j, hj, rfl⟩))))))
      rw [join_flag N, join_clear N] at this
      exact or_imp_two.mp this
  · intro l c hc
    rcases (mem c).mp hc with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ |
      ⟨j, hj, rfl⟩
    · rw [holds_two, join_ring N, join_latch N]
      exact or_imp_two.mpr (l.hold j hj)
    · rw [holds_three, join_ring N, join_latch N, join_ring N]
      exact or_imp.mpr (l.prev j hj)
    · rw [holds_three, join_ring N, join_latch N, join_clear N]
      exact or_imp.mpr (l.rest j hj)
    · rw [holds_two, join_ring N, join_flag N]
      exact or_imp_two.mpr (l.top j hj)
    · rw [holds_two, join_flag N, join_clear N]
      exact or_imp_two.mpr (l.down j hj)


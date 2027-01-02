-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### One hump for every pair of wells -/

/-- **Well depths and humps can be chosen freely.** For every pair of wells there is a channel with
one hump of any height above the two wells. -/
theorem humps [Heights H] (E : W → H) (B : W → W → H) (symm : ∀ a b, B a b = B b a)
    (deep : ∀ a b, a ≠ b → ¬ B a b ≤ E a) :
    ∃ S : Springs H W, (∀ w, S.height (S.well w) = E w) ∧
      ∀ top v w, v ≠ w → (S.Snap top v w ↔ B v w ≤ top) := by
  let Hump := {x : W × W // x.1 ≠ x.2}
  let Of : Hump → W → Prop := fun x w => w = x.1.1 ∨ w = x.1.2
  have deep' : ∀ (x : Hump) w, Of x w → ¬ B x.1.1 x.1.2 ≤ E w := by
    intro ⟨(a, b), ne⟩ w h
    rcases h with h | h
    · subst h; exact deep _ _ ne
    · subst h
      show ¬ B a _ ≤ E _
      rw [symm]; exact deep _ _ (Ne.symm ne)
  let S : Springs H W :=
    { Place := W ⊕ Hump
      near := fun x y => match x, y with
        | .inl w, .inr x => Of x w
        | .inr x, .inl w => Of x w
        | _, _ => False
      symm := by
        intro x y h
        cases x <;> cases y <;> exact h
      height := fun x => match x with
        | .inl w => E w
        | .inr x => B x.1.1 x.1.2
      well := .inl
      apart := fun e => Sum.inl.inj e
      low := by
        intro w x n
        cases x with
        | inl _ => exact n.elim
        | inr x => exact deep' x w n
      slides := by
        intro x h
        cases x with
        | inl w => exact absurd rfl (h w)
        | inr x => exact ⟨.inl x.1.1, Or.inl rfl, deep' x _ (Or.inl rfl)⟩ }
  have through : ∀ top v (z : S.Place), Thread S.near S.height S.Open top (S.well v) z →
      match z with
      | .inl w => ∃ x : Hump, Of x v ∧ Of x w ∧ B x.1.1 x.1.2 ≤ top
      | .inr x => Of x v := by
    intro top v z t
    induction t with
    | @one z n =>
      cases z with
      | inl w => exact n.elim
      | inr x => exact n
    | @more y z t f l n ih =>
      cases y with
      | inl w => exact absurd rfl (f w)
      | inr x =>
        cases z with
        | inl w => exact ⟨x, ih, n, l⟩
        | inr _ => exact n.elim
  refine ⟨S, fun _ => rfl, fun top v w ne => ⟨fun ⟨_, _, t⟩ => ?_, fun h => ?_⟩⟩
  · obtain ⟨x, hv, hw, l⟩ := through top v (.inl w) t
    have hv : v = x.1.1 ∨ v = x.1.2 := hv
    have hw : w = x.1.1 ∨ w = x.1.2 := hw
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact absurd (hv.trans hw.symm) ne
    · rw [hv, hw]; exact l
    · rw [hv, hw, symm]; exact l
    · exact absurd (hv.trans hw.symm) ne
  · let x : Hump := ⟨(v, w), ne⟩
    have up : ∀ u, Of x u → E u ≤ top := fun u hu =>
      Heights.trans ((Heights.total _ _).resolve_right (deep' x u hu)) h
    exact ⟨up v (Or.inl rfl), up w (Or.inr rfl),
      .more (y := .inr x) (.one (Or.inl rfl)) (by intro _ e; cases e) h (Or.inr rfl)⟩

/-- Depths that fall along every one-way step are enough. -/
theorem humps_play (r : W → W → Prop) (E : W → Int) (m : Int) (low : ∀ w, 0 ≤ E w)
    (high : ∀ w, E w ≤ m) (fall : ∀ v w, r v w → ¬ r w v → E w < E v) :
    ∃ (S : Springs Int W) (F : Int), 0 < F ∧
      ∀ v w, v ≠ w → (S.Snap (S.height (S.well v) + F) v w ↔ r v w) := by
  have dec : ∀ v w, Decidable (r v w) := fun _ _ => Classical.propDecidable _
  let B : W → W → Int := fun a b =>
    if r a b then (if r b a then m + 1 else m + 1 + E a)
    else (if r b a then m + 1 + E b else 2 * m + 2)
  have symm : ∀ a b, B a b = B b a := by
    intro a b
    show (if r a b then _ else _) = (if r b a then _ else _)
    by_cases h : r a b <;> by_cases k : r b a <;> simp [h, k]
  have deep : ∀ a b, a ≠ b → ¬ B a b ≤ E a := by
    intro a b _
    show ¬ (if r a b then _ else _) ≤ E a
    have := low a; have := low b; have := high a; have := high b
    by_cases h : r a b <;> by_cases k : r b a <;> simp only [h, k, if_true, if_false] <;> omega
  obtain ⟨S, base, law⟩ := humps E B symm deep
  have m0 : W → 0 ≤ m := fun w => Int.le_trans (low w) (high w)
  by_cases some : Nonempty W
  · obtain ⟨w0⟩ := some
    have := m0 w0
    refine ⟨S, m + 1, by omega, fun v w ne => ?_⟩
    rw [law _ _ _ ne, base]
    show (if r v w then _ else _) ≤ E v + (m + 1) ↔ _
    have := low v; have := low w; have := high v; have := high w
    by_cases h : r v w <;> by_cases k : r w v <;>
      simp only [h, k, if_true, if_false, iff_true, iff_false]
    · omega
    · omega
    · have := fall w v k h; omega
    · omega
  · exact ⟨S, 1, by decide, fun v => absurd ⟨v⟩ some⟩

/-- Where no circle exists, every step can lead down. The depth counts what can be reached. -/
theorem falling [Listed W] (r : W → W → Prop) (calm : ∀ w, ¬ Trail r w w) :
    ∃ (E : W → Int) (m : Int), (∀ w, 0 ≤ E w) ∧ (∀ w, E w ≤ m) ∧ ∀ v w, r v w → E w < E v := by
  have dec : ∀ v w, Decidable (Trail r v w) := fun _ _ => Classical.propDecidable _
  refine ⟨fun v => ((Listed.all : List W).countP fun w => decide (Trail r v w) : Nat),
    ((Listed.all : List W).length : Nat), fun _ => Int.ofNat_nonneg _,
    fun _ => Int.ofNat_le.2 (List.countP_le_length _), fun v w h => Int.ofNat_lt.2 ?_⟩
  exact count_lt _ (fun a _ t => decide_eq_true ((Trail.one h).join (of_decide_eq_true t)))
    ⟨w, Listed.complete w, decide_eq_true (.one h), decide_eq_false (calm w)⟩

/-- **Exactly the calm puzzles.** When every push ends in the next well, a hand of limited work
plays exactly the finite puzzles in which one-way moves alone never lead around a circle. -/
theorem snapped_iff [Listed P] (Z : Puzzle P) :
    (∃ (S : Springs Int P) (F : Int),
      ∀ p q, p ≠ q → (Z.move p q ↔ S.Snap (S.height (S.well p) + F) p q)) ↔ Calm Z := by
  refine ⟨fun ⟨S, F, h⟩ => snapped_calm S _ Z h, fun calm => ?_⟩
  obtain ⟨E, m, low, high, fall⟩ := falling (OneWay Z) calm
  obtain ⟨S, F, _, h⟩ := humps_play Z.move E m low high fun v w a b => fall v w ⟨a, b⟩
  exact ⟨S, F, fun p q ne => (h p q ne).symm⟩

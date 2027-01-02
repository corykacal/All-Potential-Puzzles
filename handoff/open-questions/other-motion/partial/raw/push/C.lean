-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-- **Any table of lowest passes is the table of a track.** -/
theorem track [Heights H] [Listed P] (p0 : P) {E : P → H} {B : P → P → H} (pass : Passes E B) :
    ∃ (T : Springs H P) (m : Nat), OnTrack T m ∧ (∀ p, T.height (T.well p) = E p) ∧
      ∀ top p q, p ≠ q → (T.Carry top p q ↔ B p q ≤ top) := by
  obtain ⟨m, pos, at_, gap, one, onto, law⟩ := in_row pass _ (Listed.all : List P)
    (Nat.le_refl _) (List.ne_nil_of_mem (Listed.complete p0))
  have one := fun x => one x (Listed.complete x)
  have law := fun x y => law x y (Listed.complete x) (Listed.complete y)
  have inj : ∀ {x y}, pos x = pos y → x = y := fun {x y} e => by
    rw [← (one x).2, e, (one y).2]
  -- a gap is higher than the wells beside it
  have step : ∀ i, i < m → ∀ top, (B (at_ i) (at_ (i + 1)) ≤ top ↔ gap i ≤ top) := by
    intro i hi top
    have a := (onto i (by omega)).2
    have b := (onto (i + 1) (by omega)).2
    rw [law _ _ (by omega) top, a, b]
    exact ⟨fun h => h i (Nat.le_refl _) (by omega), fun h j c d => by
      have : j = i := by omega
      rw [this]; exact h⟩
  have differ : ∀ i, i < m → at_ i ≠ at_ (i + 1) := by
    intro i hi e
    have a := (onto i (by omega)).2
    have b := (onto (i + 1) (by omega)).2
    rw [e] at a; omega
  have left : ∀ i, i < m → ¬ gap i ≤ E (at_ i) := fun i hi h =>
    pass.high _ _ (differ i hi) ((step i hi _).2 h)
  have right : ∀ i, i < m → ¬ gap i ≤ E (at_ (i + 1)) := fun i hi h =>
    pass.high _ _ (Ne.symm (differ i hi)) (pass.symm _ _ _ ((step i hi _).2 h))
  let height : {i : Nat // i ≤ 2 * m} → H := fun i =>
    if i.val % 2 = 0 then E (at_ (i.val / 2)) else gap (i.val / 2)
  have even : ∀ i (h : 2 * i ≤ 2 * m), height ⟨2 * i, h⟩ = E (at_ i) := by
    intro i _
    show (if (2 * i) % 2 = 0 then E (at_ (2 * i / 2)) else gap (2 * i / 2)) = _
    rw [if_pos (by omega), show 2 * i / 2 = i by omega]
  have odd : ∀ i (h : 2 * i + 1 ≤ 2 * m), height ⟨2 * i + 1, h⟩ = gap i := by
    intro i _
    show (if (2 * i + 1) % 2 = 0 then E (at_ ((2 * i + 1) / 2)) else gap ((2 * i + 1) / 2)) = _
    rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
  have le2 : ∀ p, 2 * pos p ≤ 2 * m := fun p => by have := (one p).1; omega
  let T : Springs H P :=
    { Place := {i : Nat // i ≤ 2 * m}
      near := fun x y => x.val + 1 = y.val ∨ y.val + 1 = x.val
      symm := fun h => h.symm
      height := height
      well := fun p => ⟨2 * pos p, le2 p⟩
      apart := fun e => inj (by have := congrArg Subtype.val e; simp at this; omega)
      low := by
        intro p ⟨j, hj⟩ n
        have n : 2 * pos p + 1 = j ∨ j + 1 = 2 * pos p := n
        have hp := (one p).1
        show ¬ height ⟨j, hj⟩ ≤ height ⟨2 * pos p, le2 p⟩
        rw [even (pos p) (le2 p)]
        rcases n with n | n
        · subst n
          rw [odd]
          exact left _ (by omega)
        · obtain ⟨i, e⟩ : ∃ i, pos p = i + 1 := ⟨pos p - 1, by omega⟩
          have : j = 2 * i + 1 := by omega
          subst this
          rw [odd, e]
          exact right i (by omega)
      slides := by
        intro ⟨j, hj⟩ h
        have o : j % 2 = 1 := by
          apply Classical.byContradiction
          intro o
          refine h (at_ (j / 2)) (Subtype.ext ?_)
          show j = 2 * pos (at_ (j / 2))
          rw [(onto (j / 2) (by omega)).2]
          omega
        obtain ⟨i, e⟩ : ∃ i, j = 2 * i + 1 := ⟨j / 2, by omega⟩
        subst e
        refine ⟨⟨2 * i, by omega⟩, Or.inr rfl, ?_⟩
        show ¬ height _ ≤ height _
        rw [odd, even]
        exact left i (by omega) }
  have under : ∀ i, i < m → ∀ {top}, gap i ≤ top → E (at_ i) ≤ top ∧ E (at_ (i + 1)) ≤ top :=
    fun i hi top h => ⟨Heights.trans ((Heights.total _ _).resolve_right (left i hi)) h,
      Heights.trans ((Heights.total _ _).resolve_right (right i hi)) h⟩
  -- a walk on the track meets every place in between
  have all : ∀ top (x z : T.Place), Thread T.near T.height (fun _ => True) top x z →
      ∀ k : T.Place, (x.val < k.val ∧ k.val < z.val) ∨ (z.val < k.val ∧ k.val < x.val) →
        T.height k ≤ top := by
    intro top x z t
    induction t with
    | @one z n =>
      intro k hk
      have n : x.val + 1 = z.val ∨ z.val + 1 = x.val := n
      omega
    | @more y z _ _ l n ih =>
      intro k hk
      have n : y.val + 1 = z.val ∨ z.val + 1 = y.val := n
      by_cases e : k.val = y.val
      · rw [Subtype.ext e]; exact l
      · exact ih k (by omega)
  have way : ∀ top (n i : Nat) (hi : i ≤ 2 * m) (hj : i + n + 1 ≤ 2 * m),
      (∀ k : T.Place, i < k.val → k.val < i + n + 1 → T.height k ≤ top) →
      Thread T.near T.height (fun _ => True) top ⟨i, hi⟩ ⟨i + n + 1, hj⟩ := by
    intro top n i hi
    induction n with
    | zero => exact fun _ _ => .one (Or.inl rfl)
    | succ n ih =>
      intro hj h
      refine .more (ih (by omega) fun k a b => h k a (by omega)) trivial
        (h ⟨i + n + 1, by omega⟩ ?_ ?_) (Or.inl rfl)
      · show i < i + n + 1; omega
      · show i + n + 1 < i + (n + 1) + 1; omega
  have base : ∀ p, T.height (T.well p) = E p := by
    intro p
    show height ⟨2 * pos p, le2 p⟩ = _
    rw [even, (one p).2]
  have main : ∀ top p q, pos p < pos q → (T.Carry top p q ↔ B p q ≤ top) := by
    intro top p q lt
    have hq := (one q).1
    rw [law p q lt]
    constructor
    · intro ⟨_, _, t⟩ i a b
      have := all top _ _ t ⟨2 * i + 1, by omega⟩ (Or.inl ⟨by
        show 2 * pos p < 2 * i + 1; omega, by show 2 * i + 1 < 2 * pos q; omega⟩)
      have e : T.height ⟨2 * i + 1, by omega⟩ = gap i := odd i _
      rwa [e] at this
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · rw [base]
        have := (under (pos p) (by omega) (h _ (Nat.le_refl _) lt)).1
        rwa [(one p).2] at this
      · rw [base]
        have := (under (pos q - 1) (by omega) (h _ (by omega) (by omega))).2
        rwa [show pos q - 1 + 1 = pos q by omega, (one q).2] at this
      · have t := way top (2 * pos q - 2 * pos p - 1) (2 * pos p) (le2 p) (by omega) ?_
        · have e : (⟨2 * pos p + (2 * pos q - 2 * pos p - 1) + 1, by omega⟩ : T.Place)
              = T.well q := Subtype.ext (by
            show 2 * pos p + (2 * pos q - 2 * pos p - 1) + 1 = 2 * pos q; omega)
          rw [e] at t
          exact t
        · intro ⟨k, hk⟩ a b
          have a : 2 * pos p < k := a
          have b : k < 2 * pos p + (2 * pos q - 2 * pos p - 1) + 1 := b
          rcases Nat.mod_two_eq_zero_or_one k with o | o
          · obtain ⟨i, e⟩ : ∃ i, k = 2 * i := ⟨k / 2, by omega⟩
            subst e
            have e : T.height ⟨2 * i, hk⟩ = E (at_ i) := even i _
            rw [e]
            exact (under i (by omega) (h i (by omega) (by omega))).1
          · obtain ⟨i, e⟩ : ∃ i, k = 2 * i + 1 := ⟨k / 2, by omega⟩
            subst e
            have e : T.height ⟨2 * i + 1, hk⟩ = gap i := odd i _
            rw [e]
            exact h i (by omega) (by omega)
  refine ⟨T, m, ⟨Subtype.val, fun _ _ => Subtype.ext, fun i => ⟨fun ⟨x, e⟩ => e ▸ x.2, fun h =>
    ⟨⟨i, h⟩, rfl⟩⟩, fun _ _ => Iff.rfl, fun x => ⟨fun ⟨p, e⟩ => ?_, fun h => ?_⟩⟩, base, ?_⟩
  · rw [e]; show 2 * pos p % 2 = 0; omega
  · refine ⟨at_ (x.val / 2), Subtype.ext ?_⟩
    show x.val = 2 * pos (at_ (x.val / 2))
    have := x.2
    rw [(onto (x.val / 2) (by omega)).2]
    omega
  · intro top p q ne
    have : pos p ≠ pos q := fun e => ne (inj e)
    rcases Nat.lt_or_gt_of_ne this with lt | lt
    · exact main top p q lt
    · exact ⟨fun h => pass.symm _ _ _ ((main top q p lt).1 h.back),
        fun h => ((main top q p lt).2 (pass.symm _ _ _ h)).back⟩

/-- The lowest passes of a landscape. -/
theorem passes_of [Heights H] {S : Springs H P} {B : P → P → H}
    (lowest : ∀ top p q, p ≠ q → (S.Carry top p q ↔ B p q ≤ top)) :
    Passes (fun p => S.height (S.well p)) B := by
  refine ⟨fun p q top h => ?_, fun p q r top a b c h k => ?_, fun p q ne h => ?_⟩
  · by_cases e : p = q
    · rw [← e] at h ⊢; exact h
    · exact (lowest top q p (Ne.symm e)).1 ((lowest top p q e).2 h).back
  · exact (lowest top p r a).1 (((lowest top p q b).2 h).join ((lowest top q r c).2 k))
  · obtain ⟨_, l, t⟩ := (lowest _ p q ne).2 h
    have : ∀ z, Thread S.near S.height (fun _ => True) (S.height (S.well p)) (S.well p) z →
        S.height z ≤ S.height (S.well p) → False := by
      intro z t
      induction t with
      | one n => exact S.low p _ n
      | more _ _ l _ ih => exact fun _ => ih l
    exact this _ t l

/-- **One slider on one track does what any landscape does, for every hand at once.** -/
theorem one_track [Heights H] [Listed P] (p0 : P) (S : Springs H P) (B : P → P → H)
    (lowest : ∀ top p q, p ≠ q → (S.Carry top p q ↔ B p q ≤ top)) :
    ∃ (T : Springs H P) (m : Nat), OnTrack T m ∧
      (∀ p, T.height (T.well p) = S.height (S.well p)) ∧
      ∀ top p q, p ≠ q → (T.Carry top p q ↔ S.Carry top p q) := by
  obtain ⟨T, m, a, b, c⟩ := track p0 (passes_of lowest)
  exact ⟨T, m, a, b, fun top p q ne => (c top p q ne).trans (lowest top p q ne).symm⟩

/-- With heights in whole numbers there is always a lowest pass. -/
theorem lowest_pass (S : Springs Int P) (joined : ∀ p q, p ≠ q → ∃ top, S.Carry top p q) :
    ∃ B : P → P → Int, ∀ top p q, p ≠ q → (S.Carry top p q ↔ B p q ≤ top) := by
  have h : ∀ p q, ∃ b : Int, p ≠ q → ∀ top, S.Carry top p q ↔ b ≤ top := by
    intro p q
    by_cases e : p = q
    · exact ⟨0, fun ne => absurd e ne⟩
    · obtain ⟨hi, h⟩ := joined p q e
      obtain ⟨b, hb⟩ := least (r := fun top => S.Carry top p q) (fun _ _ h l => h.mono l)
        (fun _ h => h.1) h
      exact ⟨b, fun _ => hb⟩
  exact ⟨fun p q => (h p q).choose, fun top p q ne => (h p q).choose_spec ne top⟩

theorem one_track_int [Listed P] (p0 : P) (S : Springs Int P)
    (joined : ∀ p q, p ≠ q → ∃ top, S.Carry top p q) :
    ∃ (T : Springs Int P) (m : Nat), OnTrack T m ∧
      (∀ p, T.height (T.well p) = S.height (S.well p)) ∧
      ∀ top p q, p ≠ q → (T.Carry top p q ↔ S.Carry top p q) :=
  let ⟨B, h⟩ := lowest_pass S joined
  one_track p0 S B h

/-! ### Nested puzzles on a track -/

/-- **Every finite nested puzzle is played by one slider on one track.** -/
theorem nested_track [Listed P] (p0 : P) (Z : Puzzle P) (nested : Nested Z) :
    ∃ (T : Springs Int P) (m : Nat) (F : Int), 0 < F ∧ OnTrack T m ∧
      ∀ p q, p ≠ q → (Z.move p q ↔ T.Carry (T.height (T.well p) + F) p q) := by
  have dec : ∀ p q, Decidable (Within Z p q) := fun _ _ => Classical.propDecidable _
  let all : List P := Listed.all
  let sz : P → Nat := fun p => all.countP fun q => decide (Within Z p q)
  let n := all.length
  have small : ∀ p, sz p ≤ n := fun p => List.countP_le_length _
  -- both in one set with at most `k` members
  let r : P → P → Int → Prop := fun p q k =>
    (n : Int) < k ∨ ∃ s, Within Z s p ∧ Within Z s q ∧ (sz s : Int) ≤ k
  have up : ∀ p q a b, r p q a → a ≤ b → r p q b := by
    intro p q a b h l
    rcases h with h | ⟨s, x, y, h⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨s, x, y, by omega⟩
  have pos : ∀ p q a, r p q a → (0 : Int) ≤ a := by
    intro p q a h
    rcases h with h | ⟨_, _, _, h⟩ <;> omega
  have ex : ∀ p q, ∃ b, ∀ a, r p q a ↔ b ≤ a := fun p q =>
    least (up p q) (pos p q) (Or.inl (Int.lt_succ (n : Int)) : r p q (n + 1))
  let B : P → P → Int := fun p q => (ex p q).choose + (n + 1)
  have spec : ∀ p q top, B p q ≤ top ↔ r p q (top - (n + 1)) := by
    intro p q top
    rw [(ex p q).choose_spec]
    show (ex p q).choose + (n + 1) ≤ top ↔ _
    constructor <;> intro h <;> omega
  -- a smaller set that meets a bigger one lies in it
  have inside : ∀ {s t x}, Within Z s x → Within Z t x → sz s ≤ sz t →
      ∀ y, Within Z s y → Within Z t y := by
    intro s t x hs ht l y hy
    rcases nested s t x hs ht with h | h
    · exact h y hy
    · apply Classical.byContradiction
      intro no
      have : sz t < sz s := count_lt all (fun a _ h' => decide_eq_true (h a (of_decide_eq_true h')))
        ⟨y, Listed.complete y, decide_eq_true hy, decide_eq_false no⟩
      omega
  have pass : Passes (fun p => (sz p : Int)) B := by
    refine ⟨?_, ?_, ?_⟩
    · intro p q top h
      rw [spec] at h ⊢
      exact h.imp id fun ⟨s, a, b, c⟩ => ⟨s, b, a, c⟩
    · intro p q t top _ _ _ h k
      rw [spec] at h k ⊢
      rcases h with h | ⟨s, a, b, c⟩
      · exact Or.inl h
      · rcases k with k | ⟨s', a', b', c'⟩
        · exact Or.inl k
        · refine Or.inr ?_
          rcases Nat.le_total (sz s) (sz s') with l | l
          · exact ⟨s', inside b a' l _ a, b', c'⟩
          · exact ⟨s, a, inside a' b l _ b', c⟩
    · intro p q _ h
      rw [spec] at h
      have := pos _ _ _ h
      have := small p
      omega
  obtain ⟨T, m, on, high, law⟩ := track p0 pass
  refine ⟨T, m, n + 1, by omega, on, fun p q ne => ?_⟩
  rw [law _ _ _ ne, high, spec, show (sz p : Int) + (n + 1) - (n + 1) = sz p by omega]
  constructor
  · intro h
    exact Or.inr ⟨p, Or.inl rfl, Or.inr h, Int.le_refl _⟩
  · intro h
    rcases h with h | ⟨s, a, b, c⟩
    · have := small p; omega
    · have := inside a (Or.inl rfl : Within Z p p) (by omega) q b
      exact this.resolve_left fun e => ne e.symm

/-- **Exactly the nested puzzles.** A hand of limited work that carries the part over the landscape
plays exactly the nested puzzles, and one slider on a track with humps plays all of them. -/
theorem carried_iff [Listed P] (p0 : P) (Z : Puzzle P) :
    ((∃ (S : Springs Int P) (F : Int),
        ∀ p q, p ≠ q → (Z.move p q ↔ S.Carry (S.height (S.well p) + F) p q)) ↔ Nested Z) ∧
    ((∃ (T : Springs Int P) (m : Nat) (F : Int), OnTrack T m ∧
        ∀ p q, p ≠ q → (Z.move p q ↔ T.Carry (T.height (T.well p) + F) p q)) ↔ Nested Z) := by
  refine ⟨⟨fun ⟨S, F, h⟩ => carried_nested S _ Z h, fun h => ?_⟩,
    ⟨fun ⟨S, _, F, _, h⟩ => carried_nested S _ Z h, fun h => ?_⟩⟩
  · obtain ⟨T, m, F, _, _, h⟩ := nested_track p0 Z h
    exact ⟨T, F, h⟩
  · obtain ⟨T, m, F, _, on, h⟩ := nested_track p0 Z h
    exact ⟨T, m, F, on, h⟩

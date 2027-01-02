-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

namespace PaperLayers

/-! ### Strips -/

/-- A strip with `c` creases, all of them folded, so the `c + 1` squares lie in one stack. The
crease after square `i` lies on the left border for even `i` and on the right one for odd `i`. If
the ends are long then each of them goes on beyond the border where it has no crease. -/
def strip (c : Nat) (long : Bool) : Sheets where
  Face := Fin (c + 1)
  Place := Unit
  Border := Bool
  faces _ := everyFin (c + 1)
  side _ := ()
  fold e a b := (a.1 + 1 = b.1 ∧ a.1 % 2 = e.toNat) ∨ (b.1 + 1 = a.1 ∧ b.1 % 2 = e.toNat)
  through e a := long = true ∧ ((a.1 = 0 ∧ e.toNat = 1) ∨ (a.1 = c ∧ c % 2 = e.toNat))
  fold_here _ a _ _ := mem_everyFin a
  fold_back _ _ _ h := h.symm
  fold_two _ _ h := by omega
  fold_one _ a b d h h' := Fin.ext (by omega)
  through_here _ a _ := mem_everyFin a
  through_free _ a b h h' := by
    have := a.2
    have := b.2
    omega

theorem strip_overlap {c : Nat} {long : Bool} {a b : Fin (c + 1)} (h : a ≠ b) :
    (strip c long).Overlap a b := ⟨h, (), mem_everyFin a, mem_everyFin b⟩

theorem strip_below {c : Nat} {long : Bool} (s : (strip c long).State) (a b : Fin (c + 1)) :
    s.Below a b ↔ s.height () a < s.height () b :=
  s.below_iff (mem_everyFin a) (mem_everyFin b)

/-- Square number `i` of the strip. -/
abbrev sq {c : Nat} (i : Nat) (h : i ≤ c) : Fin (c + 1) := ⟨i, Nat.lt_succ_of_le h⟩

/-- Every strip lies flat as a fan. If all layers but the last follow in order, the last one may
also lie next to the first one when the number of creases is even. -/
def fan (c : Nat) (back : Bool) (even : back = true → c % 2 = 0) : (strip c false).State where
  height _ a := if back = true ∧ a.1 = c then 1 else 2 * (a.1 : Int)
  apart _ a b _ _ ne e := by
    refine ne (Fin.ext ?_)
    dsimp only at e
    split at e <;> split at e <;> omega
  agree _ _ _ _ _ _ _ _ h := h
  pass _ _ _ _ _ h := by simp [strip] at h
  nest e a b u v f g h := by
    have := a.2
    have := b.2
    have := u.2
    have := v.2
    simp only [strip] at f g
    dsimp only at h
    cases back
    · simp at h
      omega
    · have := even rfl
      simp only [true_and] at h
      split at h <;> split at h <;> split at h <;> split at h <;> omega

/-- **Only the ends of a strip can change places alone.** In a strip of equal squares with at least
two creases, two squares can change places while all other orders stay exactly if they are the first
two, the last two, or the two ends of a strip with an even number of creases. -/
theorem end_squares {c : Nat} (two : 2 ≤ c) {i j : Fin (c + 1)} (lt : i.1 < j.1) :
    (∃ s t : (strip c false).State, s.Alone t i j) ↔
      (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 + 1 = c ∧ j.1 = c) ∨ (i.1 = 0 ∧ j.1 = c ∧ c % 2 = 0) := by
  have o : (strip c false).Overlap i j := strip_overlap fun e => by rw [e] at lt; omega
  constructor
  · intro ⟨s, h⟩
    have edge := ((alone_iff s o).1 h).2
    have l := edge false (mem_everyFin i) (mem_everyFin j)
    have r := edge true (mem_everyFin i) (mem_everyFin j)
    -- a square with a neighbor on both sides is nowhere free
    have busy : ∀ (a : Fin (c + 1)) (e : Bool), (strip c false).Free e a →
        (a.1 = 0 ∧ e.toNat = 1) ∨ (a.1 = c ∧ c % 2 = e.toNat) := by
      intro a e f
      have ha := a.2
      refine Classical.byContradiction fun no => ?_
      by_cases p : a.1 % 2 = e.toNat
      · exact f.2 (sq (a.1 + 1) (by omega)) (.inl ⟨rfl, p⟩)
      · have : e.toNat ≤ 1 := by cases e <;> simp
        exact f.2 (sq (a.1 - 1) (by omega)) (.inr ⟨by show a.1 - 1 + 1 = a.1; omega,
          by show (a.1 - 1) % 2 = _; omega⟩)
    have l' : (i.1 + 1 = j.1 ∧ i.1 % 2 = 0) ∨ (i.1 = c ∧ c % 2 = 0) ∨ (j.1 = c ∧ c % 2 = 0) := by
      rcases l with h | h | h | h
      · simp only [strip, Bool.toNat_false] at h
        omega
      · simp [strip] at h
      · have := busy i false h
        simp only [Bool.toNat_false] at this
        omega
      · have := busy j false h
        simp only [Bool.toNat_false] at this
        omega
    have r' : (i.1 + 1 = j.1 ∧ i.1 % 2 = 1) ∨ i.1 = 0 ∨ (j.1 = c ∧ c % 2 = 1) := by
      rcases r with h | h | h | h
      · simp only [strip, Bool.toNat_true] at h
        omega
      · simp [strip] at h
      · have := busy i true h
        simp only [Bool.toNat_true] at this
        omega
      · have := busy j true h
        simp only [Bool.toNat_true] at this
        omega
    omega
  · intro cases3
    -- the first two and the last two are neighbors in a fan, the ends in a fan that closes
    have make : ∀ (back : Bool), (back = true → c % 2 = 0) →
        (back = true → i.1 = 0 ∧ j.1 = c) → (back = false → i.1 + 1 = j.1 ∧ (i.1 = 0 ∨ j.1 = c)) →
        ∃ s t : (strip c false).State, s.Alone t i j := by
      intro back even h1 h2
      refine ⟨fan c back even, (alone_iff _ o).2 ⟨fun p a _ _ _ => ?_, fun e _ _ => ?_⟩⟩
      · have ha := a.2
        rw [strip_below, strip_below, strip_below, strip_below]
        simp only [fan]
        cases back
        · have := h2 rfl
          simp
          omega
        · have := h1 rfl
          simp only [true_and]
          split <;> split <;> split <;> omega
      · have free0 : i.1 = 0 → e = true → (strip c false).Free e i := by
          intro h h'
          subst h'
          refine ⟨fun k => by simp [strip] at k, fun b k => ?_⟩
          simp only [strip, Bool.toNat_true] at k
          omega
        have freec : j.1 = c → c % 2 = e.toNat → (strip c false).Free e j := by
          intro h h'
          refine ⟨fun k => by simp [strip] at k, fun b k => ?_⟩
          have := b.2
          simp only [strip] at k
          omega
        cases back
        · obtain ⟨h, h'⟩ := h2 rfl
          by_cases p : i.1 % 2 = e.toNat
          · exact .inl (.inl ⟨h, p⟩)
          · have : e.toNat ≤ 1 := by cases e <;> simp
            rcases h' with h' | h'
            · refine .inr (.inr (.inl (free0 h' ?_)))
              cases e
              · simp at p; omega
              · rfl
            · exact .inr (.inr (.inr (freec h' (by omega))))
        · obtain ⟨h, h'⟩ := h1 rfl
          have := even rfl
          cases e
          · exact .inr (.inr (.inr (freec h' (by simpa using this))))
          · exact .inr (.inr (.inl (free0 h rfl)))
    rcases cases3 with h | h | h
    · exact make false (fun h => by simp at h) (fun h => by simp at h) fun _ => by omega
    · exact make false (fun h => by simp at h) (fun h => by simp at h) fun _ => by omega
    · exact make true (fun _ => h.2.2) (fun _ => ⟨h.1, h.2.1⟩) fun h => by simp at h

/-- **A strip of equal squares enforces nothing.** Every choice of fold directions is possible. -/
theorem every_direction (c : Nat) (d : Nat → Bool) : ∃ s : (strip c false).State,
    ∀ i (h : i < c), d i = true ↔ s.Below (sq i (by omega)) (sq (i + 1) h) := by
  -- every later square lies on the same side of square `i` as square `i + 1`
  let x : Fin (c + 1) × Fin (c + 1) → Bool := fun q => if q.1.1 < q.2.1 then d q.1.1 else !d q.2.1
  have up : ∀ {u v : Fin (c + 1)}, u.1 < v.1 → x (u, v) = d u.1 := fun h => if_pos h
  have dn : ∀ {u v : Fin (c + 1)}, v.1 < u.1 → x (u, v) = !d v.1 := fun h =>
    if_neg (Nat.lt_asymm h)
  have named : (strip c false).Named x := by
    intro u v o
    have : u.1 ≠ v.1 := fun h => o.1 (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne this with h | h
    · rw [dn h, up h]
    · rw [up h, dn h, Bool.not_not]
  obtain ⟨s, hs⟩ := (folded_iff _ x named).2 fun r law => by
    cases law with
    | circle p u v w _ _ _ uv vw wu =>
      rw [holds_three]
      have uv : u.1 ≠ v.1 := fun h => uv (Fin.ext h)
      have vw : v.1 ≠ w.1 := fun h => vw (Fin.ext h)
      have wu : w.1 ≠ u.1 := fun h => wu (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne uv with a | a <;> rcases Nat.lt_or_gt_of_ne vw with b | b <;>
        rcases Nat.lt_or_gt_of_ne wu with e | e <;> simp only [up, dn, a, b, e] <;>
        first
          | omega
          | (cases d u.1 <;> simp; done)
          | (cases d v.1 <;> simp; done)
          | (cases d w.1 <;> simp; done)
    | pass e u v w f t => simp [strip] at t
    | nest e u v w z f g uw wv =>
      rw [holds_three]
      have uw : u.1 ≠ w.1 := fun h => uw (Fin.ext h)
      have wv : w.1 ≠ v.1 := fun h => wv (Fin.ext h)
      simp only [strip] at f g
      by_cases low : u.1 < w.1
      · rw [up low, dn (show v.1 < w.1 by omega), up (show v.1 < z.1 by omega)]
        cases d v.1 <;> simp
      · by_cases zw : z.1 < w.1
        · rw [dn (show w.1 < u.1 by omega), up (show w.1 < v.1 by omega)]
          cases d w.1 <;> simp
        · rw [dn (show w.1 < u.1 by omega), up (show w.1 < v.1 by omega)]
          cases d w.1 <;> simp
  refine ⟨s, fun i h => ?_⟩
  rw [← hs _ _ (strip_overlap fun e => by have := congrArg Fin.val e; simp at this), up (by simp)]

theorem nx_eq (m k : Nat) : (k + 1 = m ∧ nx m k = 0) ∨ (k + 1 ≠ m ∧ nx m k = k + 1) := by
  unfold nx
  split <;> omega

/-- A closed band of `m` squares, folded into one stack. -/
def band (m : Nat) (four : 4 ≤ m) (even : m % 2 = 0) : Sheets where
  Face := Fin m
  Place := Unit
  Border := Bool
  faces _ := everyFin m
  side _ := ()
  fold e a b := (nx m a.1 = b.1 ∧ a.1 % 2 = e.toNat) ∨ (nx m b.1 = a.1 ∧ b.1 % 2 = e.toNat)
  through _ _ := False
  fold_here _ a _ _ := mem_everyFin a
  fold_back _ _ _ h := h.symm
  fold_two _ a h := by
    have := nx_eq m a.1
    omega
  fold_one _ a b d h h' := Fin.ext (by
    have := a.2
    have := b.2
    have := d.2
    have := nx_eq m a.1
    have := nx_eq m b.1
    have := nx_eq m d.1
    dsimp only at h h'
    omega)
  through_here _ _ h := h.elim
  through_free _ _ _ h := h.elim

/-- **A folded band is stiff.** No two squares of a closed band can change places alone. -/
theorem band_frozen {m : Nat} (four : 4 ≤ m) (even : m % 2 = 0) {i j : Fin m} (ne : i ≠ j) :
    ¬ ∃ s t : (band m four even).State, s.Alone t i j := by
  intro ⟨s, h⟩
  have o : (band m four even).Overlap i j := ⟨ne, (), mem_everyFin i, mem_everyFin j⟩
  have edge := ((alone_iff s o).1 h).2
  have busy : ∀ (a : Fin m) (e : Bool), ¬ (band m four even).Free e a := by
    intro a e f
    have ha := a.2
    have : e.toNat ≤ 1 := by cases e <;> simp
    by_cases p : a.1 % 2 = e.toNat
    · exact f.2 ⟨nx m a.1, by unfold nx; split <;> omega⟩ (.inl ⟨rfl, p⟩)
    · by_cases z : a.1 = 0
      · exact f.2 ⟨m - 1, by omega⟩ (.inr ⟨by show nx m (m - 1) = _; unfold nx; split <;> omega,
          by show (m - 1) % 2 = _; omega⟩)
      · exact f.2 ⟨a.1 - 1, by omega⟩ (.inr
          ⟨by show nx m (a.1 - 1) = _; unfold nx; split <;> omega,
          by show (a.1 - 1) % 2 = _; omega⟩)
  have both : ∀ e, (band m four even).fold e i j := fun e => by
    rcases edge e (mem_everyFin i) (mem_everyFin j) with h | h | h | h
    · exact h
    · exact h.1.elim
    · exact absurd h (busy i e)
    · exact absurd h (busy j e)
  have l := both false
  have r := both true
  have := i.2
  have := j.2
  simp only [band, Bool.toNat_false, Bool.toNat_true] at l r
  have := nx_eq m i.1
  have := nx_eq m j.1
  omega

end PaperLayers

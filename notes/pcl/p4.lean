-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
/-! ## Steps that leave the reading alone -/

section Walk

variable {n : Nat} {T : Tray n} {on : Fin T.E → Prop}

/-- The places that the sliders show. -/
def reads (t : State n) : Fin n → Nat := fun i => (t.o i / 2).toNat

theorem shown_arr (t : State n) : shown (arr t) = reads t := rfl

/-- Two arrangements that differ by one step of one part. -/
def Near (t u : State n) : Prop :=
  ∃ p, Face (arr t p) (arr u p) ∧ ∀ q, q ≠ p → arr u q = arr t q

theorem Near.symm {t u : State n} (h : Near t u) : Near u t := by
  obtain ⟨p, f, o⟩ := h
  exact ⟨p, by simp only [Face] at f ⊢; omega, fun q hq => (o q hq).symm⟩

theorem Near.slide {t u : State n} (h : Near t u) : Slide (arr t) (arr u) := by
  obtain ⟨p, f, o⟩ := h
  refine ⟨(arr u p).x - (arr t p).x, (arr u p).y - (arr t p).y, (arr u p).z - (arr t p).z, f,
    fun q => ?_⟩
  by_cases e : q = p
  · subst e
    exact .inr (place_eq (by omega) (by omega) (by omega))
  · exact .inl (o q e)

/-- One slider moves by one cell. -/
theorem near_slider {t u : State n} (i : Fin n) (hX : u.X = t.X) (hh : u.h = t.h)
    (one : (u.o i - t.o i).natAbs = 1) (rest : ∀ j, j ≠ i → u.o j = t.o j) : Near t u := by
  refine ⟨.slider i, by simp only [Face, arr]; omega, fun q hq => ?_⟩
  cases q with
  | slider j =>
    have := rest j fun e => hq (congrArg Part.slider e)
    simp only [arr, this]
  | bar => simp only [arr, hX, hh]
  | card => rfl

/-- The bar moves by one cell. -/
theorem near_bar {o : Fin n → Int} {X X' h h' : Int}
    (one : (X' - X).natAbs + (h' - h).natAbs = 1) : Near ⟨o, X, h⟩ ⟨o, X', h'⟩ := by
  refine ⟨.bar, by simp only [Face, arr]; omega, fun q hq => ?_⟩
  cases q with
  | slider j => rfl
  | bar => exact absurd rfl hq
  | card => rfl

/-- A chain of steps of single parts during which the sliders always show the same places. -/
inductive Quiet (T : Tray n) (on : Fin T.E → Prop) (t : State n) : State n → Prop
  | start : Ok T on t → Quiet T on t t
  | step {u v : State n} : Quiet T on t u → Near u v → Ok T on v → reads v = reads u → Quiet T on t v

theorem Quiet.finish {t u : State n} (h : Quiet T on t u) : Ok T on u := by
  cases h <;> assumption

theorem Quiet.trans {t u v : State n} (h : Quiet T on t u) (g : Quiet T on u v) : Quiet T on t v := by
  induction g with
  | start _ => exact h
  | step _ near ok same ih => exact ih.step near ok same

theorem Quiet.symm {t u : State n} (h : Quiet T on t u) : Quiet T on u t := by
  induction h with
  | start ok => exact .start ok
  | step g near ok same ih =>
    exact ((Quiet.start ok).step near.symm g.finish same.symm).trans ih

/-- The bar is up at the end of the tray and the sliders show `x`. -/
def home (x : Fin n → Nat) : State n := ⟨fun i => 2 * (x i : Int), 0, 1⟩

theorem reads_home (x : Fin n → Nat) : reads (home x) = x := by
  funext i
  show (2 * (x i : Int) / 2).toNat = x i
  rw [show 2 * (x i : Int) / 2 = x i by omega]
  rfl

theorem up_ok {o : Fin n → Int} {X : Int} (o0 : ∀ i, 0 ≤ o i)
    (o1 : ∀ i, o i ≤ 2 * (T.m i : Int) - 2) (even : ∀ i, o i % 2 = 0) (x0 : 0 ≤ X)
    (x1 : X ≤ 3 * (T.E : Int) + 1) (x2 : ∀ _ : Fin n, X ≤ 3 * (T.E : Int)) :
    Ok T on ⟨o, X, 1⟩ :=
  ⟨o0, o1, x0, x1, x2, .inl ⟨rfl, even⟩⟩

theorem home_ok {x : Fin n → Nat} (hx : ∀ i, x i < T.m i) : Ok T on (home x) :=
  up_ok (fun i => by omega) (fun i => by have := hx i; omega) (fun i => by omega) (by omega)
    (by omega) (fun _ => by omega)

/-- While the bar is up it slides along the whole tray. -/
theorem along {o : Fin n → Int} (o0 : ∀ i, 0 ≤ o i) (o1 : ∀ i, o i ≤ 2 * (T.m i : Int) - 2)
    (even : ∀ i, o i % 2 = 0) : ∀ k : Nat, (k : Int) ≤ 3 * (T.E : Int) + 1 →
      (∀ _ : Fin n, (k : Int) ≤ 3 * (T.E : Int)) → Quiet T on ⟨o, 0, 1⟩ ⟨o, k, 1⟩
  | 0, _, _ => .start (up_ok o0 o1 even (by omega) (by omega) fun _ => by omega)
  | k + 1, h, g =>
    (along o0 o1 even k (by omega) fun i => by have := g i; omega).step (near_bar (by omega))
      (up_ok o0 o1 even (by omega) h g) rfl

/-- From every arrangement the bar can be lifted and brought home, and the sliders show the same
places all the time. -/
theorem to_home {t : State n} (ok : Ok T on t) : Quiet T on t (home (reads t)) := by
  have lifted : ∀ {o : Fin n → Int} {X : Int}, Ok T on ⟨o, X, 1⟩ →
      Quiet T on ⟨o, X, 1⟩ (home (reads ⟨o, X, 1⟩)) := by
    intro o X ok
    have even : ∀ i, o i % 2 = 0 := by
      rcases ok.held with h | h
      · exact h.2
      · exact absurd h.1 (by simp)
    have o0 := ok.o0
    have x0 := ok.x0
    have x1 := ok.x1
    have x2 := ok.x2
    simp only at o0 x0 x1 x2
    have e : home (reads ⟨o, X, 1⟩) = ⟨o, 0, 1⟩ := by
      have : (fun i => 2 * ((o i / 2).toNat : Int)) = o := by
        funext i
        have h0 := o0 i
        have := even i
        have := Int.toNat_of_nonneg (show 0 ≤ o i / 2 by omega)
        omega
      simp only [home, reads, this]
    have xt := Int.toNat_of_nonneg x0
    have a := along (T := T) (on := on) o0 ok.o1 even X.toNat (by omega) fun i => by
      have := x2 i; omega
    rw [e]
    rw [show ((X.toNat : Nat) : Int) = X by omega] at a
    exact a.symm
  have sunk : ∀ {o : Fin n → Int} {X : Int}, Ok T on ⟨o, X, 0⟩ → (∀ i, o i % 2 = 0) →
      Quiet T on ⟨o, X, 0⟩ (home (reads ⟨o, X, 0⟩)) := by
    intro o X ok even
    have ok' : Ok T on ⟨o, X, 1⟩ := up_ok ok.o0 ok.o1 even ok.x0 ok.x1 ok.x2
    exact ((Quiet.start ok).step (near_bar (by omega)) ok' rfl).trans (lifted ok')
  obtain ⟨o, X, h⟩ := t
  rcases ok.held with ⟨h1, _⟩ | ⟨h0, j, oj, e, pockets⟩
  · simp only at h1
    subst h1
    exact lifted ok
  · simp only at h0 e pockets
    subst h0
    have pw := (pockets (T.rule j).who).1 rfl
    have others : ∀ i, i ≠ (T.rule j).who → o i % 2 = 0 := fun i hi => by
      obtain ⟨k, hk, _⟩ := (pockets i).2 hi
      omega
    by_cases odd : o (T.rule j).who % 2 = 0
    · refine sunk ok fun i => ?_
      by_cases hi : i = (T.rule j).who
      · rw [hi]
        exact odd
      · exact others i hi
    · have ok' : Ok T on ⟨fun i => if i = (T.rule j).who then 2 * ((T.rule j).low : Int) else o i,
          X, 0⟩ := by
        refine ⟨fun i => ?_, fun i => ?_, ok.x0, ok.x1, ok.x2, .inr ⟨rfl, j, oj, e, fun i => ?_⟩⟩
        · have := ok.o0 i
          simp only at this ⊢
          split <;> omega
        · have h1 := ok.o1 i
          have := T.inside j
          simp only at h1 ⊢
          split
          · rename_i w
            rw [w]
            omega
          · omega
        · simp only
          split
          · rename_i w
            exact ⟨fun _ => by omega, fun no => absurd w no⟩
          · exact pockets i
      have same : reads ⟨fun i => if i = (T.rule j).who then 2 * ((T.rule j).low : Int) else o i,
          X, 0⟩ = reads ⟨o, X, 0⟩ := by
        funext i
        simp only [reads]
        split
        · rename_i w
          rw [w]
          exact congrArg Int.toNat (by omega)
        · rfl
      have there := sunk ok' fun i => by
        split
        · omega
        · rename_i w
          exact others i w
      rw [same] at there
      have near : Near ⟨o, X, 0⟩ ⟨fun i => if i = (T.rule j).who then 2 * ((T.rule j).low : Int)
          else o i, X, 0⟩ := by
        refine near_slider (T.rule j).who rfl rfl ?_ fun i hi => ?_
        · simp only [if_true]
          omega
        · simp only [if_neg hi]
      exact ((Quiet.start ok).step near ok' same).trans there

end Walk


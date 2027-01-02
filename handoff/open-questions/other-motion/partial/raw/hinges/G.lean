-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import F
namespace OneLever
open Motion
variable {P V I J E : Type}
namespace Sketch
set_option linter.unusedSectionVars false
variable {G : Sketch V P E} [Listed (Part V P E)] {lever latch : Bool}

/-- The free lever turns. -/
theorem swing {s : St V P E} (g : G.Good s) (h : lever = true) (l : s.lift = true)
    (d : s.drop = false) (g' : G.Good { s with lift := false, drop := true }) :
    Hush G lever latch s { s with lift := false, drop := true } := by
  have up : ∀ i, (St.pos { s with lift := false, drop := true } i).z - (s.pos i).z = 1 →
      i = .drop := by
    intro i
    cases i <;> simp [St.pos, val, l]
  have down : ∀ i, (St.pos { s with lift := false, drop := true } i).z - (s.pos i).z = -1 →
      i = .lift := by
    intro i
    cases i <;> simp [St.pos, val, d]
  refine .one ⟨_, _, hop_z g g' (fun i => by cases i <;> rfl) (.inr (.inr ⟨h, by simp [l], ?_⟩))
    (fun _ => by rw [l, d]; rfl) (fun a b => absurd (a.symm.trans b) (by simp))⟩ rfl
  intro i j hi hj
  rw [up i hi, down j hj]
  constructor <;> intro x z b <;> cases b

/-- **Everything can be put to rest.** -/
theorem to_home {s : St V P E} (g : G.Good s) (tied : Tied lever s) {p : P}
    (see : s.plate = G.high p) : Hush G lever latch s (G.home p) := by
  have no : ∀ e : E, ¬ only (Sum.inl p : P ⊕ E) (.inr e) = true := fun e h => by
    cases only_iff.1 h
  have g1 : G.Good { s with on := fun k => s.on k || only (.inl p) k } :=
    have back : ∀ e : E, (s.on (.inr e) || only (.inl p) (.inr e)) = true →
        s.on (.inr e) = true := fun e h => by
      rcases Bool.or_eq_true .. ▸ h with h | h
      · exact h
      · exact absurd h (no e)
    { r1 := g.r1
      r2 := g.r2
      s1 := fun z => by obtain ⟨k, e, o⟩ := g.s1 z; exact ⟨k, e, by simp [o]⟩
      s2 := fun z => by obtain ⟨k, e, o⟩ := g.s2 z; exact ⟨k, e, by simp [o]⟩
      b1 := g.b1
      b2 := g.b2
      rest := fun k v o r => by
        rcases Bool.or_eq_true .. ▸ o with o | o
        · exact g.rest k v o r
        · cases only_iff.1 o; exact congrFun see v
      rise := fun e v o => g.rise e v (back e o)
      sink := fun e v o => g.sink e v (back e o)
      lift := fun e o => g.lift e (back e o)
      drop := fun e o => g.drop e (back e o)
      latch := fun e o => g.latch e (back e o)
      button := fun e o => g.button e (back e o) }
  have h1 : Hush G lever latch s _ := side g g1
    (.inl ⟨fun k h => by simp [h], .inl rfl, .inl rfl⟩)
  obtain ⟨g2, h2⟩ := settle (lever := lever) (latch := latch) g1 (k := .inl p)
    (by simp [only_iff.2 rfl])
  -- now every other bar leaves, and the grips are free
  have free : ∀ up down lift drop la bu, G.Good
      { plate := s.plate, on := only (.inl p), up := up, down := down, lift := lift, drop := drop,
        latch := la, button := bu, bolt := true, x1 := G.spot (.inl p), z1 := true,
        x2 := G.spot (.inl p), z2 := false } := fun _ _ _ _ _ _ =>
    { r1 := spot_in _
      r2 := spot_in _
      s1 := fun _ => ⟨_, rfl, only_iff.2 rfl⟩
      s2 := fun _ => ⟨_, rfl, only_iff.2 rfl⟩
      b1 := fun _ => rfl
      b2 := fun _ => rfl
      rest := fun k v o _ => by cases only_iff.1 o; exact congrFun see v
      rise := fun e _ o => absurd o (no e)
      sink := fun e _ o => absurd o (no e)
      lift := fun e o => absurd o (no e)
      drop := fun e o => absurd o (no e)
      latch := fun e o => absurd o (no e)
      button := fun e o => absurd o (no e) }
  have h3 := side (lever := lever) (latch := latch) g2
    (free s.up s.down s.lift s.drop s.latch s.button)
    (.inr ⟨fun k h => by simp [h], .inl rfl, .inl rfl⟩)
  have h4 := sink (lever := lever) (latch := latch) (free s.up s.down s.lift s.drop s.latch s.button)
    (free (fun _ => false) (fun _ => false) s.lift s.drop s.latch s.button)
    (fun _ h => by cases h) (fun _ h => by cases h) id id (fun _ => ⟨rfl, rfl⟩) id id id id (.inl rfl)
  have h5 := rise (lever := lever) (latch := latch)
    (free (fun _ => false) (fun _ => false) s.lift s.drop s.latch s.button)
    (free (fun _ => false) (fun _ => false) s.lift s.drop s.latch true)
    (fun _ h => h) (fun _ h => h) id id (fun _ => ⟨rfl, rfl⟩) (fun _ => rfl) id id id
  have h6 := sink (lever := lever) (latch := latch)
    (free (fun _ => false) (fun _ => false) s.lift s.drop s.latch true)
    (free (fun _ => false) (fun _ => false) s.lift s.drop false true)
    (fun _ h => h) (fun _ h => h) id id (fun _ => ⟨rfl, rfl⟩) id id id id (.inr ⟨rfl, rfl, rfl⟩)
  have h7 := sink (lever := lever) (latch := latch)
    (free (fun _ => false) (fun _ => false) s.lift s.drop false true)
    (free (fun _ => false) (fun _ => false) s.lift s.drop false false)
    (fun _ h => h) (fun _ h => h) id id (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) id id id
    (.inl rfl)
  have most := ((((h1.trans h2).trans h3).trans h4).trans h5).trans (h6.trans h7)
  refine most.trans ?_
  have goal : G.home p = { G.home p with plate := s.plate } := by rw [see]; rfl
  rw [goal]
  by_cases y : lever = true
  · have t := tied y
    cases l : s.lift
    · rw [l] at t
      rw [show s.drop = true from t]
      exact .stay
    · rw [l] at t
      rw [show s.drop = false from t]
      exact swing (free _ _ _ _ _ _) y rfl rfl (free _ _ _ _ _ _)
  · exact (sink (free _ _ _ _ _ _) (free (fun _ => false) (fun _ => false) false s.drop false false)
      (fun _ h => h) (fun _ h => h) (fun h => by cases h) id (fun h => absurd h y) id id id id
      (.inl rfl)).trans (rise (free _ _ _ _ _ _)
        (free (fun _ => false) (fun _ => false) false true false false)
      (fun _ h => h) (fun _ h => h) id (fun _ => rfl) (fun h => absurd h y) id id id id)

/-- The grip of the move `e` stands up and the other ones don't. -/
noncomputable def grip (e : E) : E → Bool := fun e' => only (.inr e : E ⊕ E) (.inr e')

theorem grip_iff {e e' : E} : grip e e' = true ↔ e' = e := by simp [grip, only]

theorem grip_self (e : E) : grip e e = true := grip_iff.2 rfl

/-- **Every move can be made with one push that the player sees.** -/
theorem make_move (u : G.Suits lever latch) (e : E) : ∃ a b : St V P E,
    Hush G lever latch (G.home (G.src e)) a ∧ a.plate = G.high (G.src e) ∧
    Hop G lever latch a b ∧ b.plate = G.high (G.dst e) := by
  let p := G.src e
  have no : ∀ e : E, ¬ only (Sum.inl p : P ⊕ E) (.inr e) = true := fun e h => by
    cases only_iff.1 h
  have g0 := home_good (G := G) p
  have g1 : G.Good { G.home p with down := grip e } :=
    { g0 with sink := fun e _ o => absurd o (no e), drop := fun e o => absurd o (no e) }
  have h1 : Hush G lever latch _ _ := rise g0 g1 (fun _ h => h) (fun _ h => by cases h) id id
    (fun _ => ⟨rfl, rfl⟩) id id id id
  have good : ∀ (on : P ⊕ E → Bool) (k : P ⊕ E), on k = true →
      (∀ k, on k = true → k = .inl p ∨ k = .inr e) →
      G.Good { G.home p with down := grip e, on := on, x1 := G.spot k, x2 := G.spot k } := by
    intro on k ok only
    have this' : ∀ e', on (.inr e') = true → e' = e := fun e' h => by
      rcases only _ h with h | h
      · cases h
      · exact Sum.inr.inj h
    exact
      { r1 := spot_in _
        r2 := spot_in _
        s1 := fun _ => ⟨_, rfl, ok⟩
        s2 := fun _ => ⟨_, rfl, ok⟩
        b1 := fun _ => rfl
        b2 := fun _ => rfl
        rest := fun k v o _ => by rcases only k o with h | h <;> subst h <;> rfl
        rise := fun e' v o r => by cases this' e' o; exact r.1
        sink := fun e' v o r => by cases this' e' o; exact r.1.trans (grip_self e).symm
        lift := fun e' o => rfl
        drop := fun e' o => by cases this' e' o; exact grip_self e
        latch := fun e' o _ => rfl
        button := fun e' o _ => rfl }
  have g2 := good (fun k => only (.inl p) k || only (.inr e) k) (.inl p)
    (by simp [only_iff.2 rfl]) (fun k h => by simpa [only_iff] using h)
  have h2 : Hush G lever latch _ _ := side g1 g2
    (.inl ⟨fun k h => by
      have h : only (.inl p) k = true := h
      simp [h], .inl rfl, .inl rfl⟩)
  have both : (only (.inl p) (.inr e) || only (.inr e) (.inr e : P ⊕ E)) = true := by
    simp [only_iff.2 rfl]
  obtain ⟨_, h3⟩ := settle (lever := lever) (latch := latch) g2 (k := .inr e) both
  have g3 := good (fun k => only (.inl p) k || only (.inr e) k) (.inr e)
    (by simp [only_iff.2 rfl]) (fun k h => by simpa [only_iff] using h)
  have g4 := good (only (.inr e)) (.inr e) (only_iff.2 rfl) fun k h => .inr (only_iff.1 h)
  have h4 : Hush G lever latch _ _ := side g3 g4
    (.inr ⟨fun k h => by
      have h : only (.inr e) k = true := h
      show (only _ _ || only _ _) = true
      simp [h], .inl rfl, .inl rfl⟩)
  have all := ((h1.trans h2).trans h3).trans h4
  have mine : ∀ e' : E, only (.inr e : P ⊕ E) (.inr e') = true → e' = e := fun e' h =>
    Sum.inr.inj (only_iff.1 h)
  have final : ∀ up down lift drop la, up e = lift → down e = drop → (G.one e → la = lift) →
      (∀ v, G.Rises e v → lift = true) → (∀ v, G.Sinks e v → drop = false) →
      G.Good { G.home p with plate := G.high (G.dst e), on := only (.inr e), up := up,
                             down := down, lift := lift, drop := drop, latch := la,
                             x1 := G.spot (.inr e), x2 := G.spot (.inr e) } := by
    intro up down lift drop la hu hd hl hr hs
    exact
      { r1 := spot_in _
        r2 := spot_in _
        s1 := fun _ => ⟨_, rfl, only_iff.2 rfl⟩
        s2 := fun _ => ⟨_, rfl, only_iff.2 rfl⟩
        b1 := fun _ => rfl
        b2 := fun _ => rfl
        rest := fun k v o r => by cases only_iff.1 o; exact Eq.symm r
        rise := fun e' v o r => by cases mine e' o; exact r.2.trans ((hu.trans (hr v r)).symm)
        sink := fun e' v o r => by cases mine e' o; exact r.2.trans ((hd.trans (hs v r)).symm)
        lift := fun e' o => by cases mine e' o; exact hu
        drop := fun e' o => by cases mine e' o; exact hd
        latch := fun e' o i => by cases mine e' o; exact hu.trans (hl i).symm
        button := fun e' o _ => rfl }
  have plates : ∀ v, G.high (G.src e) v = G.high (G.dst e) v ∨ G.Rises e v ∨ G.Sinks e v := by
    intro v
    unfold Rises Sinks
    cases G.high (G.src e) v <;> cases G.high (G.dst e) v <;> simp
  have bit : ∀ b : Bool, val b - val false = 1 → b = true := fun b => by
    cases b <;> simp [val]
  have bit' : ∀ b : Bool, val false - val b = -1 → b = true := fun b => by
    cases b <;> simp [val]
  by_cases y : lever = true
  · have g5 := final (grip e) (fun _ => false) true false true (grip_self e) rfl (fun _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl)
    refine ⟨_, _, all, rfl, ⟨_, _, hop_z g4 g5 (fun i => by cases i <;> rfl)
      (.inr (.inr ⟨y, by simp [home], ?_⟩)) (fun _ => rfl) (fun a => by cases a)⟩, rfl⟩
    intro i j hi hj
    have up : (∃ v, i = .plate v ∧ G.Rises e v) ∨ i = .up e ∨ i = .lift ∨ i = .latch := by
      cases i with
      | plate v =>
        have hi : val (G.high (G.dst e) v) - val (G.high (G.src e) v) = 1 := hi
        rcases plates v with h | h | h
        · rw [h] at hi; omega
        · exact .inl ⟨v, rfl, h⟩
        · rw [h.1, h.2] at hi; simp [val] at hi
      | up e' => cases grip_iff.1 (bit _ hi); exact .inr (.inl rfl)
      | lift => exact .inr (.inr (.inl rfl))
      | latch => exact .inr (.inr (.inr rfl))
      | down e' =>
        have hi : val false - val (grip e e') = 1 := hi
        revert hi; cases grip e e' <;> simp [val]
      | drop => simp [St.pos, home, val] at hi
      | _ => simp only [St.pos] at hi; omega
    have down : (∃ v, j = .plate v ∧ G.Sinks e v) ∨ j = .down e ∨ j = .drop := by
      cases j with
      | plate v =>
        have hj : val (G.high (G.dst e) v) - val (G.high (G.src e) v) = -1 := hj
        rcases plates v with h | h | h
        · rw [h] at hj; omega
        · rw [h.1, h.2] at hj; simp [val] at hj
        · exact .inl ⟨v, rfl, h⟩
      | down e' => cases grip_iff.1 (bit' _ hj); exact .inr (.inl rfl)
      | drop => exact .inr (.inr rfl)
      | up e' =>
        have hj : val (grip e e') - val false = -1 := hj
        revert hj; cases grip e e' <;> simp [val]
      | lift => simp [St.pos, home, val] at hj
      | latch => simp [St.pos, home, val] at hj
      | _ => simp only [St.pos] at hj; omega
    have clash : ∀ v, G.Rises e v → ¬ G.Sinks e v := fun v a b => by
      have := a.1.symm.trans b.1; cases this
    rcases up with ⟨v, rfl, r⟩ | rfl | rfl | rfl <;> rcases down with ⟨w, rfl, k⟩ | rfl | rfl <;>
      constructor <;> intro x z b <;> cases b
    · exact clash _ r (by assumption)
    · exact clash _ (by assumption) k
  · have lv := y
    rcases u.way.resolve_left y e with y | ⟨y, one⟩
    · have g5 := final (grip e) (grip e) true true true (grip_self e) (grip_self e) (fun _ => rfl)
        (fun _ _ => rfl) (fun v h => absurd h (y v))
      refine ⟨_, _, all, rfl, ⟨_, _, hop_z g4 g5 (fun i => by cases i <;> rfl)
        (.inl ?_) (fun h => absurd h lv) (fun a => by cases a)⟩, rfl⟩
      intro i
      cases i <;> simp only [St.pos, home] <;> first | omega | exact (val_up (fun h => by cases h)).1 | skip
      rename_i v
      refine (val_up fun h => ?_).1
      rcases plates v with k | k | k
      · exact k ▸ h
      · exact k.2
      · exact absurd k (y v)
    · have g5 := final (fun _ => false) (fun _ => false) false false false rfl rfl (fun _ => rfl)
        (fun v h => absurd h (y v)) (fun v h => rfl)
      refine ⟨_, _, all, rfl, ⟨_, _, hop_z g4 g5 (fun i => by cases i <;> rfl)
        (.inr (.inl ?_)) (fun h => absurd h lv) (fun a => by cases a)⟩, rfl⟩
      intro i
      cases i <;> simp only [St.pos, home] <;> first | omega | exact (val_down (fun h => by cases h)).2 | skip
      rename_i v
      refine (val_down fun h => ?_).2
      rcases plates v with k | k | k
      · exact k.trans h
      · exact absurd k (y v)
      · exact k.1

end Sketch
end OneLever

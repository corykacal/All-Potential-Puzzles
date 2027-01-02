-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import E
namespace OneLever
open Motion
variable {P V I J E : Type}

theorem val_up {a b : Bool} (h : a = true → b = true) : 0 ≤ val b - val a ∧ val b - val a ≤ 1 := by
  revert h; cases a <;> cases b <;> simp [val]

theorem val_down {a b : Bool} (h : b = true → a = true) :
    -1 ≤ val b - val a ∧ val b - val a ≤ 0 := by
  revert h; cases a <;> cases b <;> simp [val]

theorem val_self (a : Bool) : val a - val a = 0 := by omega

namespace Sketch
set_option linter.unusedSectionVars false

/-- One push between two arrangements. -/
def Hop (G : Sketch V P E) [Listed (Part V P E)] (lever latch : Bool) (s s' : St V P E) : Prop :=
  ∃ w t, (G.box lever latch).Push s.pos s'.pos w t

/-- Pushes that the player does not see. -/
inductive Hush (G : Sketch V P E) [Listed (Part V P E)] (lever latch : Bool) (s : St V P E) :
    St V P E → Prop
  | stay : Hush G lever latch s s
  | step {a b} : Hush G lever latch s a → Hop G lever latch a b → b.plate = a.plate →
      Hush G lever latch s b

variable {G : Sketch V P E} [Listed (Part V P E)] {lever latch : Bool}

theorem Hush.trans {a b c : St V P E} (p : Hush G lever latch a b) (q : Hush G lever latch b c) :
    Hush G lever latch a c := by
  induction q with
  | stay => exact p
  | step _ h e ih => exact .step ih h e

theorem Hush.one {a b : St V P E} (h : Hop G lever latch a b) (e : b.plate = a.plate) :
    Hush G lever latch a b := .step .stay h e

/-- Bars go in or out, a slider goes along its lane. -/
theorem side {s : St V P E} (g : G.Good s) {on : P ⊕ E → Bool} {x1 x2 : Int}
    (g' : G.Good { s with on := on, x1 := x1, x2 := x2 })
    (h : ((∀ k, s.on k = true → on k = true) ∧ (x1 = s.x1 ∨ x1 = s.x1 + 1) ∧
        (x2 = s.x2 ∨ x2 = s.x2 + 1)) ∨
      (∀ k, on k = true → s.on k = true) ∧ (x1 = s.x1 ∨ x1 = s.x1 - 1) ∧
        (x2 = s.x2 ∨ x2 = s.x2 - 1)) :
    Hush G lever latch s { s with on := on, x1 := x1, x2 := x2 } := by
  refine .one ⟨_, _, hop_x g g' (fun i => by cases i <;> rfl) ?_⟩ rfl
  rcases h with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
  · left
    intro i
    cases i <;> simp only [St.pos] <;> first | exact val_up (h _) | omega
  · right
    intro i
    cases i <;> simp only [St.pos] <;> first | exact val_down (h _) | omega

/-- The second slider goes along its lane. -/
theorem lane2 : ∀ (n : Nat) (s : St V P E) (y : Int), G.Good s → s.z2 = true → 0 ≤ y →
    y ≤ 2 * G.top → (y - s.x2 = n ∨ s.x2 - y = n) →
    G.Good { s with x2 := y } ∧ Hush G lever latch s { s with x2 := y }
  | 0, s, y, g, _, _, _, h => by
    have : y = s.x2 := by omega
    subst this; exact ⟨g, .stay⟩
  | n + 1, s, y, g, z, h0, h1, h => by
    have ok : ∀ x, 0 ≤ x → x ≤ 2 * (G.top : Int) → G.Good { s with x2 := x } := fun x a b =>
      { g with r2 := ⟨a, b⟩, s2 := fun e => absurd (z.symm.trans e) (by simp) }
    have r := g.r2
    refine ⟨ok y h0 h1, ?_⟩
    rcases h with h | h
    · have g1 := ok (s.x2 + 1) (by omega) (by omega)
      exact (side g (on := s.on) (x1 := s.x1) g1 (.inl ⟨fun _ h => h, .inl rfl, .inr rfl⟩)).trans
        (lane2 n _ y g1 z h0 h1 (.inl (by simp only; omega))).2
    · have g1 := ok (s.x2 - 1) (by omega) (by omega)
      exact (side g (on := s.on) (x1 := s.x1) g1 (.inr ⟨fun _ h => h, .inl rfl, .inr rfl⟩)).trans
        (lane2 n _ y g1 z h0 h1 (.inr (by simp only; omega))).2

theorem lane1 : ∀ (n : Nat) (s : St V P E) (y : Int), G.Good s → s.z1 = false → 0 ≤ y →
    y ≤ 2 * G.top → (y - s.x1 = n ∨ s.x1 - y = n) →
    G.Good { s with x1 := y } ∧ Hush G lever latch s { s with x1 := y }
  | 0, s, y, g, _, _, _, h => by
    have : y = s.x1 := by omega
    subst this; exact ⟨g, .stay⟩
  | n + 1, s, y, g, z, h0, h1, h => by
    have ok : ∀ x, 0 ≤ x → x ≤ 2 * (G.top : Int) → G.Good { s with x1 := x } := fun x a b =>
      { g with r1 := ⟨a, b⟩, s1 := fun e => absurd (z.symm.trans e) (by simp) }
    have r := g.r1
    refine ⟨ok y h0 h1, ?_⟩
    rcases h with h | h
    · have g1 := ok (s.x1 + 1) (by omega) (by omega)
      exact (side g (on := s.on) (x2 := s.x2) g1 (.inl ⟨fun _ h => h, .inr rfl, .inl rfl⟩)).trans
        (lane1 n _ y g1 z h0 h1 (.inl (by simp only; omega))).2
    · have g1 := ok (s.x1 - 1) (by omega) (by omega)
      exact (side g (on := s.on) (x2 := s.x2) g1 (.inr ⟨fun _ h => h, .inr rfl, .inl rfl⟩)).trans
        (lane1 n _ y g1 z h0 h1 (.inr (by simp only; omega))).2

/-- Parts that the player does not see go up. -/
theorem rise {s : St V P E} (g : G.Good s) {up down lift drop button bolt z1 z2}
    (g' : G.Good { s with up := up, down := down, lift := lift, drop := drop, button := button,
                          bolt := bolt, z1 := z1, z2 := z2 })
    (hu : ∀ e, s.up e = true → up e = true) (hd : ∀ e, s.down e = true → down e = true)
    (hl : s.lift = true → lift = true) (hr : s.drop = true → drop = true)
    (ht : lever = true → s.lift = lift ∧ s.drop = drop)
    (hb : s.button = true → button = true) (ho : s.bolt = true → bolt = true)
    (h1 : s.z1 = true → z1 = true) (h2 : s.z2 = true → z2 = true) :
    Hush G lever latch s { s with up := up, down := down, lift := lift, drop := drop,
                                  button := button, bolt := bolt, z1 := z1, z2 := z2 } := by
  refine .one ⟨_, _, hop_z g g' (fun i => by cases i <;> rfl) (.inl fun i => ?_)
    (fun h => by rw [(ht h).1, (ht h).2]) (fun a b => absurd (a.symm.trans b) (by simp))⟩ rfl
  cases i <;> simp only [St.pos] <;>
    first
    | omega
    | exact (val_up (hu _)).1
    | exact (val_up (hd _)).1
    | exact (val_up hl).1
    | exact (val_up hr).1
    | exact (val_up hb).1
    | exact (val_up ho).1
    | exact (val_up h1).1
    | exact (val_up h2).1

/-- Parts that the player does not see go down. -/
theorem sink {s : St V P E} (g : G.Good s) {up down lift drop latch' button bolt z1 z2}
    (g' : G.Good { s with up := up, down := down, lift := lift, drop := drop, latch := latch',
                          button := button, bolt := bolt, z1 := z1, z2 := z2 })
    (hu : ∀ e, up e = true → s.up e = true) (hd : ∀ e, down e = true → s.down e = true)
    (hl : lift = true → s.lift = true) (hr : drop = true → s.drop = true)
    (ht : lever = true → s.lift = lift ∧ s.drop = drop)
    (hb : button = true → s.button = true) (ho : bolt = true → s.bolt = true)
    (h1 : z1 = true → s.z1 = true) (h2 : z2 = true → s.z2 = true)
    (hk : latch' = s.latch ∨ latch' = false ∧ s.button = true ∧ button = true) :
    Hush G lever latch s { s with up := up, down := down, lift := lift, drop := drop,
                                  latch := latch', button := button, bolt := bolt,
                                  z1 := z1, z2 := z2 } := by
  have ha : latch' = true → s.latch = true := by
    rcases hk with h | ⟨h, _⟩
    · rw [h]; exact id
    · rw [h]; exact fun h => by cases h
  refine .one ⟨_, _, hop_z g g' (fun i => by cases i <;> rfl) (.inr (.inl fun i => ?_))
    (fun h => by rw [(ht h).1, (ht h).2]) (fun a b => ?_)⟩ rfl
  · cases i <;> simp only [St.pos] <;>
      first
      | omega
      | exact (val_down (hu _)).2
      | exact (val_down (hd _)).2
      | exact (val_down hl).2
      | exact (val_down hr).2
      | exact (val_down ha).2
      | exact (val_down hb).2
      | exact (val_down ho).2
      | exact (val_down h1).2
      | exact (val_down h2).2
  · rcases hk with h | ⟨_, h⟩
    · exact absurd ((a.symm.trans h.symm).trans b) (by simp)
    · exact h

/-- The place of the pocket of a bar. -/
def spot (G : Sketch V P E) (k : P ⊕ E) : Int := 2 * G.idx k

theorem spot_in (k : P ⊕ E) : 0 ≤ G.spot k ∧ G.spot k ≤ 2 * G.top := by
  have := G.idx_lt k
  unfold spot; omega

theorem distance (x y : Int) : ∃ n : Nat, y - x = n ∨ x - y = n :=
  ⟨(y - x).natAbs, by omega⟩

/-- The second slider goes into the pocket of the bar `k`. -/
theorem enter2 {s : St V P E} (g : G.Good s) (b : s.bolt = true) {k} (o : s.on k = true) :
    G.Good { s with x2 := G.spot k, z2 := false } ∧
      Hush G lever latch s { s with x2 := G.spot k, z2 := false } := by
  have g1 : G.Good { s with z2 := true } :=
    { g with s2 := fun e => (by cases e), b2 := fun e => absurd (b.symm.trans e) (by simp) }
  have h1 : Hush G lever latch s { s with z2 := true } :=
    rise g g1 (fun _ h => h) (fun _ h => h) id id (fun _ => ⟨rfl, rfl⟩) id id id fun _ => rfl
  obtain ⟨n, hn⟩ := distance s.x2 (G.spot k)
  obtain ⟨g2, h2⟩ := lane2 (lever := lever) (latch := latch) n _ _ g1 rfl (spot_in k).1
    (spot_in k).2 hn
  have g3 : G.Good { s with x2 := G.spot k, z2 := false } :=
    { g2 with s2 := fun _ => ⟨k, rfl, o⟩, b2 := fun _ => rfl }
  exact ⟨g3, (h1.trans h2).trans (sink g2 g3 (fun _ h => h) (fun _ h => h) id id
    (fun _ => ⟨rfl, rfl⟩) id id id (fun _ => rfl) (.inl rfl))⟩

theorem enter1 {s : St V P E} (g : G.Good s) (b : s.bolt = false) {k} (o : s.on k = true) :
    G.Good { s with x1 := G.spot k, z1 := true } ∧
      Hush G lever latch s { s with x1 := G.spot k, z1 := true } := by
  have g1 : G.Good { s with z1 := false } :=
    { g with s1 := fun e => (by cases e), b1 := fun e => absurd (b.symm.trans e) (by simp) }
  have h1 : Hush G lever latch s { s with z1 := false } :=
    sink g g1 (fun _ h => h) (fun _ h => h) id id (fun _ => ⟨rfl, rfl⟩) id id
      (fun h => by cases h) id (.inl rfl)
  obtain ⟨n, hn⟩ := distance s.x1 (G.spot k)
  obtain ⟨g2, h2⟩ := lane1 (lever := lever) (latch := latch) n _ _ g1 rfl (spot_in k).1
    (spot_in k).2 hn
  have g3 : G.Good { s with x1 := G.spot k, z1 := true } :=
    { g2 with s1 := fun _ => ⟨k, rfl, o⟩, b1 := fun _ => rfl }
  exact ⟨g3, (h1.trans h2).trans (rise g2 g3 (fun _ h => h) (fun _ h => h) id id
    (fun _ => ⟨rfl, rfl⟩) id id (fun _ => rfl) id)⟩

/-- Both sliders go into the pocket of `k`. -/
theorem settle {s : St V P E} (g : G.Good s) {k} (o : s.on k = true) :
    G.Good { s with x1 := G.spot k, z1 := true, x2 := G.spot k, z2 := false, bolt := true } ∧
      Hush G lever latch s
        { s with x1 := G.spot k, z1 := true, x2 := G.spot k, z2 := false, bolt := true } := by
  have low : ∃ x2 z2 b, G.Good { s with x2 := x2, z2 := z2, bolt := b } ∧ b = false ∧
      Hush G lever latch s { s with x2 := x2, z2 := z2, bolt := b } := by
    cases b : s.bolt
    · refine ⟨s.x2, s.z2, s.bolt, g, b, .stay⟩
    · obtain ⟨g1, h1⟩ := enter2 (lever := lever) (latch := latch) g b o
      have g2 : G.Good { s with x2 := G.spot k, z2 := false, bolt := false } :=
        { g1 with b1 := fun e => (by cases e), b2 := fun _ => rfl }
      exact ⟨_, _, _, g2, rfl, h1.trans (sink g1 g2 (fun _ h => h) (fun _ h => h) id id
        (fun _ => ⟨rfl, rfl⟩) id (fun h => by cases h) id id (.inl rfl))⟩
  obtain ⟨x2, z2, b, g1, rfl, h1⟩ := low
  obtain ⟨g2, h2⟩ := enter1 (lever := lever) (latch := latch) g1 rfl (k := k) o
  have g3 : G.Good { s with x1 := G.spot k, z1 := true, x2 := x2, z2 := z2, bolt := true } :=
    { g2 with b1 := fun _ => rfl, b2 := fun e => by cases e }
  have h3 := rise (lever := lever) (latch := latch) g2 g3 (fun _ h => h) (fun _ h => h) id id
    (fun _ => ⟨rfl, rfl⟩) id (fun _ => rfl) id id
  obtain ⟨g4, h4⟩ := enter2 (lever := lever) (latch := latch) g3 rfl (k := k) o
  exact ⟨g4, ((h1.trans h2).trans h3).trans h4⟩

open Classical in
/-- Only the bar `k` is in. -/
noncomputable def only (k : P ⊕ E) : P ⊕ E → Bool := fun k' => decide (k' = k)

theorem only_iff {k k' : P ⊕ E} : only k k' = true ↔ k' = k := by simp [only]

/-- The arrangement in which everything rests in the position `p`. -/
noncomputable def home (G : Sketch V P E) (p : P) : St V P E where
  plate := G.high p
  on := only (.inl p)
  up _ := false
  down _ := false
  lift := false
  drop := true
  latch := false
  button := false
  bolt := true
  x1 := G.spot (.inl p)
  z1 := true
  x2 := G.spot (.inl p)
  z2 := false

theorem home_good (p : P) : G.Good (G.home p) := by
  have no : ∀ e : E, ¬ only (Sum.inl p : P ⊕ E) (.inr e) = true := fun e h => by
    cases only_iff.1 h
  exact
    { r1 := spot_in _
      r2 := spot_in _
      s1 := fun _ => ⟨_, rfl, only_iff.2 rfl⟩
      s2 := fun _ => ⟨_, rfl, only_iff.2 rfl⟩
      b1 := fun _ => rfl
      b2 := fun _ => rfl
      rest := fun k v o _ => by cases only_iff.1 o; rfl
      rise := fun e _ o => absurd o (no e)
      sink := fun e _ o => absurd o (no e)
      lift := fun e o => absurd o (no e)
      drop := fun e o => absurd o (no e)
      latch := fun e o => absurd o (no e)
      button := fun e o => absurd o (no e) }

end Sketch
end OneLever

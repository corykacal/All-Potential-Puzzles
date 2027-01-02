-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! # Whole puzzles

A position is a picture of `n` bits. A circuit of `g` gates looks at two pictures and accepts or
rejects. The machine holds two pictures and a flag ball that says which of them is shown. -/

namespace MarbleLogic
namespace Whole

abbrev Pic (n : Nat) := Fin n → Bool

/-- A wire is a bit of one of the two pictures or a gate. -/
abbrev Wire (n g : Nat) := (Bool × Fin n) ⊕ Fin g

/-- A wire together with a value that it should have. -/
abbrev Need (n g : Nat) := Wire n g × Bool

/-- Gate `w` is on exactly when its two inputs `gate w false` and `gate w true` have the stated
values. This covers AND, OR, NAND and NOR gates with negations. The circuit accepts when `out` is
met. Gates read earlier gates only. -/
structure Circuit (n g : Nat) where
  gate : Fin g → Bool → Need n g
  out : Need n g
  order : ∀ w k v, (gate w k).1 = .inr v → v.1 < w.1

section
variable {n g : Nat}

def value (X : Bool → Pic n) (val : Fin g → Bool) : Wire n g → Bool
  | .inl (s, i) => X s i
  | .inr w => val w

def runs (K : Circuit n g) (X : Bool → Pic n) : Nat → Fin g → Bool
  | 0, _ => false
  | t + 1, w => decide (value X (runs K X t) (K.gate w false).1 = (K.gate w false).2) &&
      decide (value X (runs K X t) (K.gate w true).1 = (K.gate w true).2)

/-- The value of every gate on the pictures `X false` and `X true`. -/
def val (K : Circuit n g) (X : Bool → Pic n) : Fin g → Bool := runs K X g

/-- The wire has the stated value. -/
def Met (K : Circuit n g) (X : Bool → Pic n) (a : Need n g) : Prop :=
  value X (val K X) a.1 = a.2

instance (K : Circuit n g) (X : Bool → Pic n) (a : Need n g) : Decidable (Met K X a) :=
  inferInstanceAs (Decidable (_ = _))

def opp (a : Need n g) : Need n g := (a.1, !a.2)

def pair (p q : Pic n) : Bool → Pic n
  | false => p
  | true => q

/-- The circuit accepts the two pictures. -/
def Accepts (K : Circuit n g) (p q : Pic n) : Prop := Met K (pair p q) K.out

variable {K : Circuit n g} {X : Bool → Pic n}

theorem met_opp {a : Need n g} : Met K X (opp a) ↔ ¬ Met K X a := by
  unfold Met opp
  cases value X (val K X) a.1 <;> cases a.2 <;> simp

theorem runs_stable : ∀ t (w : Fin g), w.1 < t → runs K X t w = runs K X (t + 1) w := by
  intro t
  induction t with
  | zero => intro w h; omega
  | succ t ih =>
    intro w h
    have key : ∀ k, value X (runs K X t) (K.gate w k).1 = value X (runs K X (t + 1)) (K.gate w k).1 := by
      intro k
      cases e : (K.gate w k).1 with
      | inl a => rfl
      | inr v => have := K.order w k v e; exact ih v (by omega)
    show (decide _ && decide _) = (decide _ && decide _)
    rw [key false, key true]

theorem on_iff (w : Fin g) : val K X w = true ↔ ∀ k, Met K X (K.gate w k) := by
  have : val K X w = runs K X (g + 1) w := runs_stable g w w.2
  rw [this]
  show (decide _ && decide _) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨fun h k => by cases k; exact h.1; exact h.2, fun h => ⟨h false, h true⟩⟩

theorem off_iff (w : Fin g) : val K X w = false ↔ ∃ k, Met K X (opp (K.gate w k)) := by
  constructor
  · intro h
    by_cases a : Met K X (K.gate w false)
    · by_cases b : Met K X (K.gate w true)
      · have := (on_iff (K := K) (X := X) w).mpr (fun k => by cases k; exact a; exact b)
        rw [h] at this; cases this
      · exact ⟨true, met_opp.mpr b⟩
    · exact ⟨false, met_opp.mpr a⟩
  · intro ⟨k, h⟩
    cases e : val K X w with
    | false => rfl
    | true => exact absurd ((on_iff w).mp e k) (met_opp.mp h)

/-! ## Uses -/

/-- What use number `i` needs. Gate `w` has the uses 4w to 4w+3: both inputs as stated, for the
claim that the gate is on, and both inputs the other way, for the claim that it is off. The last
use belongs to the flag. -/
def thing (K : Circuit n g) (i : Fin (4 * g + 1)) : Need n g :=
  if h : i.1 = 4 * g then K.out
  else if i.1 % 4 = 0 then K.gate ⟨i.1 / 4, by omega⟩ false
  else if i.1 % 4 = 1 then K.gate ⟨i.1 / 4, by omega⟩ true
  else if i.1 % 4 = 2 then opp (K.gate ⟨i.1 / 4, by omega⟩ false)
  else opp (K.gate ⟨i.1 / 4, by omega⟩ true)

def useOn (w : Fin g) (k : Bool) : Fin (4 * g + 1) :=
  ⟨4 * w.1 + (if k then 1 else 0), by split <;> omega⟩

def useOff (w : Fin g) (k : Bool) : Fin (4 * g + 1) :=
  ⟨4 * w.1 + (if k then 3 else 2), by split <;> omega⟩

theorem thing_top {i : Fin (4 * g + 1)} (h : i.1 = 4 * g) : thing K i = K.out := by
  unfold thing; rw [dif_pos h]

theorem thing_on (w : Fin g) (k : Bool) : thing K (useOn w k) = K.gate w k := by
  cases k
  · have e : (⟨(4 * w.1 + 0) / 4, by omega⟩ : Fin g) = w := Fin.ext (by simp)
    unfold thing useOn
    simp only [Bool.false_eq_true, if_false]
    rw [dif_neg (by omega), if_pos (by omega), e]
  · have e : (⟨(4 * w.1 + 1) / 4, by omega⟩ : Fin g) = w := Fin.ext (by simp; omega)
    unfold thing useOn
    simp only [if_true]
    rw [dif_neg (by omega), if_neg (by omega), if_pos (by omega), e]

theorem thing_off (w : Fin g) (k : Bool) : thing K (useOff w k) = opp (K.gate w k) := by
  cases k
  · have e : (⟨(4 * w.1 + 2) / 4, by omega⟩ : Fin g) = w := Fin.ext (by simp; omega)
    unfold thing useOff
    simp only [Bool.false_eq_true, if_false]
    rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), e]
  · have e : (⟨(4 * w.1 + 3) / 4, by omega⟩ : Fin g) = w := Fin.ext (by simp; omega)
    unfold thing useOff
    simp only [if_true]
    rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), e]

/-! ## The machine -/

/-- The balls. `bit s i` holds bit `i` of picture `s`. `lock s i` keeps it in place. `on w` claims
that gate `w` is on, `off w` claims that it is off, and a relay carries one use. -/
inductive Ball (n g : Nat)
  | bit (s : Bool) (i : Fin n)
  | lock (s : Bool) (i : Fin n)
  | flag
  | on (w : Fin g)
  | off (w : Fin g)
  | relay (i : Fin (4 * g + 1))
  deriving DecidableEq

/-- Two stations, or three stations in a row: `some false`, `none`, `some true`. -/
def Place : Ball n g → Type
  | .bit _ _ => Option Bool
  | .lock _ _ => Bool
  | .flag => Option Bool
  | .on _ => Bool
  | .off _ => Option Bool
  | .relay _ => Bool

/-- On a track with three stations every move begins or ends in the middle. -/
def along : (b : Ball n g) → Place b → Place b → Prop
  | .bit _ _, p, q => p ≠ q ∧ (p = none ∨ q = none)
  | .lock _ _, p, q => p ≠ q
  | .flag, p, q => p ≠ q ∧ (p = none ∨ q = none)
  | .on _, p, q => p ≠ q
  | .off _, p, q => p ≠ q ∧ (p = none ∨ q = none)
  | .relay _, p, q => p ≠ q

/-- The pairs of stations that may not both be occupied. -/
def clash (K : Circuit n g) : (b : Ball n g) → Place b → (c : Ball n g) → Place c → Prop
  | .lock s i, p, .bit t j, q => p = true ∧ q = none ∧ t = s ∧ j = i
  | .lock s i, p, .lock t j, q => p = true ∧ q = false ∧ t = s ∧ j.1 = i.1 + 1
  | .flag, p, .lock s i, q => q = false ∧ i.1 = 0 ∧ p ≠ some (!s)
  | .flag, p, .relay i, q => p = none ∧ q = false ∧ i.1 = 4 * g
  | .on w, p, .relay i, q => p = true ∧ q = false ∧ ∃ k, i = useOn w k
  | .off w, p, .relay i, q => q = false ∧ ∃ k, p = some k ∧ i = useOff w k
  | .relay i, p, .relay j, q => p = true ∧ q = false ∧ prev (thing K) i = some j
  | .relay i, p, .on w, q =>
      p = true ∧ q = false ∧ prev (thing K) i = none ∧ thing K i = (.inr w, true)
  | .relay i, p, .off w, q =>
      p = true ∧ q = none ∧ prev (thing K) i = none ∧ thing K i = (.inr w, false)
  | .relay i, p, .bit s j, q =>
      p = true ∧ prev (thing K) i = none ∧ ∃ v, thing K i = (.inl (s, j), v) ∧ q ≠ some v
  | _, _, _, _ => False

/-- **The machine of a circuit.** No track has a fork or a ring. -/
def machine (K : Circuit n g) : Machine where
  Ball := Ball n g
  Place := Place
  track := along
  clash := clash K

/-- The one shown move: the flag passes between the middle and the far end. -/
def pass (K : Circuit n g) : (machine K).Label Unit
  | .flag, none, some true => some ()
  | .flag, some true, none => some ()
  | _, _, _ => none

theorem even (K : Circuit n g) : (machine K).Even (pass K) := by
  constructor
  · intro b p q h
    cases b <;> first
      | exact ⟨fun e => h.1 e.symm, h.2.symm⟩
      | exact fun e => h e.symm
  · intro b p q
    cases b <;> try rfl
    cases p with
    | none => cases q with
      | none => rfl
      | some q => cases q <;> rfl
    | some p => cases p <;> cases q with
      | none => rfl
      | some q => cases q <;> rfl

def sideOf : Option Bool → Bool
  | some true => true
  | _ => false

/-- Which picture is shown. In the middle the flag still shows the picture `false`. -/
def side (σ : (machine K).State) : Bool := sideOf (σ .flag)

def bits (σ : (machine K).State) (s : Bool) : Pic n := fun i => (σ (.bit s i) : Option Bool).getD false

/-- The shown picture. -/
def pic (σ : (machine K).State) : Pic n := bits σ (side σ)

/-! ### Facts about legal states -/

theorem yes {b : Bool} (h : b = false → False) : b = true := by
  cases b with
  | true => rfl
  | false => exact (h rfl).elim

theorem side_flag (σ : (machine K).State) : (σ .flag : Option Bool) ≠ some (!side σ) := by
  unfold side
  generalize (σ .flag : Option Bool) = f
  cases f with
  | none => simp
  | some v => cases v <;> decide

def lev : Wire n g → Nat
  | .inl _ => 0
  | .inr w => w.1 + 1

theorem gate_lev (w : Fin g) (k : Bool) : lev (K.gate w k).1 ≤ w.1 := by
  cases e : (K.gate w k).1 with
  | inl a => exact Nat.zero_le _
  | inr v => have := K.order w k v e; show v.1 + 1 ≤ _; omega

section
variable {σ : (machine K).State} (l : (machine K).Legal σ)
include l

theorem lock_next {s : Bool} {i j : Fin n} (e : j.1 = i.1 + 1) (h : σ (.lock s i) = true) :
    σ (.lock s j) = true := by
  exact yes fun q => absurd ⟨h, q, rfl, e⟩ (l (.lock s i) (.lock s j) (by intro t; cases t; omega))

/-- The flag locks every bit of the shown picture, and in the middle it locks both pictures. -/
theorem locked {s : Bool} (h : (σ .flag : Option Bool) ≠ some (!s)) (i : Fin n) :
    σ (.lock s i) = true := by
  have : ∀ t, ∀ i : Fin n, i.1 = t → σ (.lock s i) = true := by
    intro t
    induction t with
    | zero =>
      intro i e
      exact yes fun q => absurd ⟨q, e, h⟩ (l .flag (.lock s i) (by intro t; cases t))
    | succ t ih =>
      intro i e
      exact lock_next l (i := ⟨t, by omega⟩) e (ih _ rfl)
  exact this _ i rfl

theorem bit_known {s : Bool} (h : (σ .flag : Option Bool) ≠ some (!s)) (i : Fin n) :
    σ (.bit s i) = some (bits σ s i) := by
  unfold bits
  cases q : (σ (.bit s i) : Option Bool) with
  | some v => rfl
  | none =>
    exact absurd ⟨locked l h i, q, rfl, rfl⟩ (l (.lock s i) (.bit s i) (by intro t; cases t))

/-- Every claim is true: a raised relay, a gate ball that says on, a gate ball that says off. -/
theorem claims_true : ∀ t, (∀ i, lev (thing K i).1 ≤ t → σ (.relay i) = true →
      Met K (bits σ) (thing K i)) ∧
    ∀ w : Fin g, w.1 ≤ t → (σ (.on w) = true → val K (bits σ) w = true) ∧
      ((σ (.off w) : Option Bool) ≠ none → val K (bits σ) w = false) := by
  have rails : ∀ t, (∀ i, lev (thing K i).1 ≤ t → σ (.relay i) = true →
      Met K (bits σ) (thing K i)) → ∀ w : Fin g, w.1 ≤ t →
      (σ (.on w) = true → val K (bits σ) w = true) ∧
      ((σ (.off w) : Option Bool) ≠ none → val K (bits σ) w = false) := by
    intro t h w hw
    constructor
    · intro o
      refine (on_iff w).mpr fun k => ?_
      have r : σ (.relay (useOn w k)) = true := by
        exact yes fun q => absurd ⟨o, q, k, rfl⟩ (l (.on w) (.relay (useOn w k)) (by intro t; cases t))
      have := h (useOn w k) (by rw [thing_on]; exact Nat.le_trans (gate_lev w k) hw) r
      rwa [thing_on] at this
    · intro o
      cases e : (σ (.off w) : Option Bool) with
      | none => exact absurd e o
      | some k =>
        refine (off_iff w).mpr ⟨k, ?_⟩
        have r : σ (.relay (useOff w k)) = true := by
          exact yes fun q => absurd ⟨q, k, e, rfl⟩ (l (.off w) (.relay (useOff w k)) (by intro t; cases t))
        have := h (useOff w k) (by rw [thing_off]; exact Nat.le_trans (gate_lev w k) hw) r
        rwa [thing_off] at this
  have chain : ∀ t, (∀ i, prev (thing K) i = none → lev (thing K i).1 ≤ t → σ (.relay i) = true →
      Met K (bits σ) (thing K i)) → ∀ i, lev (thing K i).1 ≤ t → σ (.relay i) = true →
      Met K (bits σ) (thing K i) := by
    intro t h
    have : ∀ r, ∀ i : Fin (4 * g + 1), i.1 < r → lev (thing K i).1 ≤ t → σ (.relay i) = true →
        Met K (bits σ) (thing K i) := by
      intro r
      induction r with
      | zero => intro i hi; omega
      | succ r ih =>
        intro i hi hl hr
        cases e : prev (thing K) i with
        | none => exact h i e hl hr
        | some j =>
          have lt := prev_lt e
          rw [← prev_lit e] at hl ⊢
          refine ih j (by omega) hl ?_
          exact yes fun q => absurd ⟨hr, q, e⟩ (l (.relay i) (.relay j) (by intro t; cases t; omega))
    exact fun i => this (i.1 + 1) i (Nat.lt_succ_self _)
  have input : ∀ i a v, prev (thing K) i = none → thing K i = (.inl a, v) →
      σ (.relay i) = true → Met K (bits σ) (thing K i) := by
    intro i (s, j) v e h r
    rw [h]
    show (σ (.bit s j) : Option Bool).getD false = v
    by_cases q : (σ (.bit s j) : Option Bool) = some v
    · rw [q]; rfl
    · exact absurd ⟨r, e, v, h, q⟩ (l (.relay i) (.bit s j) (by intro t; cases t))
  intro t
  induction t with
  | zero =>
    have a := chain 0 fun i e h r => by
      cases q : thing K i with
      | mk u v => cases u with
        | inl a => rw [← q]; exact input i a v e q r
        | inr w => rw [q] at h; exact absurd h (by simp [lev])
    exact ⟨a, rails 0 a⟩
  | succ t ih =>
    have a := chain (t + 1) fun i e h r => by
      cases q : thing K i with
      | mk u v => cases u with
        | inl a => rw [← q]; exact input i a v e q r
        | inr w =>
          rw [q] at h
          have hw : w.1 ≤ t := by have : w.1 + 1 ≤ t + 1 := h; omega
          show val K (bits σ) w = v
          cases v with
          | true =>
            refine (ih.2 w hw).1 ?_
            exact yes fun o => absurd ⟨r, o, e, q⟩ (l (.relay i) (.on w) (by intro t; cases t))
          | false =>
            exact (ih.2 w hw).2 fun o => 
              absurd ⟨r, o, e, q⟩ (l (.relay i) (.off w) (by intro t; cases t))
    exact ⟨a, rails (t + 1) a⟩

/-- When the flag is in the middle the circuit accepts the two pictures. -/
theorem middle_accepts (h : (σ .flag : Option Bool) = none) :
    Accepts K (bits σ false) (bits σ true) := by
  let top : Fin (4 * g + 1) := ⟨4 * g, by omega⟩
  have r : σ (.relay top) = true := by
    exact yes fun q => absurd ⟨h, q, rfl⟩ (l .flag (.relay top) (by intro t; cases t))
  have := (claims_true l (lev (thing K top).1)).1 top (Nat.le_refl _) r
  rw [thing_top rfl] at this
  have e : pair (bits σ false) (bits σ true) = bits σ := by funext s; cases s <;> rfl
  unfold Accepts; rw [e]; exact this

end

/-! ### Claims can always be taken back

Claims are ranked so that a claim is only needed by claims of higher rank. The highest one can
always be taken back. -/

/-- Gate balls and relays stand for claims. -/
def Claim : Ball n g → Prop
  | .on _ => True
  | .off _ => True
  | .relay _ => True
  | _ => False

/-- The ball claims something at this station. -/
def Busy : (b : Ball n g) → Place b → Prop
  | .on _, p => p = true
  | .off _, p => p ≠ none
  | .relay _, p => p = true
  | _, _ => False

/-- The same state with all claims taken back. -/
def calm (σ : (machine K).State) : (machine K).State
  | .bit s i => σ (.bit s i)
  | .lock s i => σ (.lock s i)
  | .flag => σ .flag
  | .on _ => false
  | .off _ => none
  | .relay _ => false

def rank (K : Circuit n g) : Ball n g → Nat
  | .on w => (w.1 + 1) * (4 * g + 2)
  | .off w => (w.1 + 1) * (4 * g + 2)
  | .relay i => lev (thing K i).1 * (4 * g + 2) + 1 + i.1
  | _ => 0

theorem rank_use {w : Fin g} {k : Bool} {i : Fin (4 * g + 1)}
    (h : (thing K i).1 = (K.gate w k).1) : rank K (.relay i) < (w.1 + 1) * (4 * g + 2) := by
  have a := gate_lev (K := K) w k
  have b := Nat.mul_le_mul_right (4 * g + 2) a
  have c := i.2
  show lev (thing K i).1 * (4 * g + 2) + 1 + i.1 < _
  rw [h, Nat.succ_mul]; omega

theorem not_busy_calm {σ : (machine K).State} (b : Ball n g) : ¬ Busy b (calm σ b) := by
  cases b <;> simp [Busy, calm]

theorem calm_of {σ : (machine K).State} (h : ∀ b, ¬ Busy b (σ b)) : calm σ = σ := by
  funext b
  cases b with
  | bit s i => rfl
  | lock s i => rfl
  | flag => rfl
  | on w =>
    show false = (σ (.on w) : Bool)
    have : ¬ (σ (.on w) : Bool) = true := h (.on w)
    revert this; generalize (σ (.on w) : Bool) = x; cases x <;> simp
  | off w =>
    show none = (σ (.off w) : Option Bool)
    have : ¬ (σ (.off w) : Option Bool) ≠ none := h (.off w)
    exact (Classical.not_not.mp this).symm
  | relay w =>
    show false = (σ (.relay w) : Bool)
    have : ¬ (σ (.relay w) : Bool) = true := h (.relay w)
    revert this; generalize (σ (.relay w) : Bool) = x; cases x <;> simp

/-- An idle claim ball clashes with nothing on its own account. -/
theorem idle_first {b c : Ball n g} {p : Place b} {q : Place c} (h : clash K b p c q)
    (d : Claim b) : Busy b p := by
  cases b with
  | bit s i => exact d.elim
  | lock s i => exact d.elim
  | flag => exact d.elim
  | on w => cases c <;> first | exact h.elim | exact h.1
  | off w =>
    cases c <;> first | exact h.elim | skip
    obtain ⟨_, k, e, _⟩ := h
    show p ≠ none
    rw [e]; simp
  | relay i => cases c <;> first | exact h.elim | exact h.1

/-- An idle claim ball is in the way only of claims of higher rank and of the flag in the middle. -/
theorem idle_second {σ : (machine K).State} {b c : Ball n g} {q : Place c}
    (h : clash K b (σ b) c q) (d : Claim c) (nq : ¬ Busy c q)
    (f : (σ .flag : Option Bool) ≠ none) : Busy b (σ b) ∧ rank K c < rank K b := by
  cases c with
  | bit s i => exact d.elim
  | lock s i => exact d.elim
  | flag => exact d.elim
  | on w =>
    cases b <;> first | exact h.elim | skip
    rename_i i
    obtain ⟨h1, _, _, h4⟩ := h
    refine ⟨h1, ?_⟩
    show (w.1 + 1) * (4 * g + 2) < lev (thing K i).1 * (4 * g + 2) + 1 + i.1
    rw [h4]; show _ < (w.1 + 1) * (4 * g + 2) + 1 + i.1; omega
  | off w =>
    cases b <;> first | exact h.elim | skip
    rename_i i
    obtain ⟨h1, _, _, h4⟩ := h
    refine ⟨h1, ?_⟩
    show (w.1 + 1) * (4 * g + 2) < lev (thing K i).1 * (4 * g + 2) + 1 + i.1
    rw [h4]; show _ < (w.1 + 1) * (4 * g + 2) + 1 + i.1; omega
  | relay j =>
    cases b with
    | bit s i => exact h.elim
    | lock s i => exact h.elim
    | flag => exact absurd h.1 f
    | on w =>
      obtain ⟨h1, _, k, e⟩ := h
      exact ⟨h1, rank_use (k := k) (by rw [e, thing_on])⟩
    | off w =>
      obtain ⟨_, k, e, e'⟩ := h
      refine ⟨?_, rank_use (k := k) (by rw [e', thing_off]; rfl)⟩
      show (σ (.off w) : Option Bool) ≠ none
      rw [e]; simp
    | relay i =>
      obtain ⟨h1, _, e⟩ := h
      refine ⟨h1, ?_⟩
      have := prev_lt e
      show lev (thing K j).1 * (4 * g + 2) + 1 + j.1 < lev (thing K i).1 * (4 * g + 2) + 1 + i.1
      rw [prev_lit e]; omega

/-- All claim balls. -/
def claims (n g : Nat) : List (Ball n g) :=
  (numbers g).map .on ++ ((numbers g).map .off ++ (numbers (4 * g + 1)).map .relay)

theorem claims_length : (claims n g).length = 6 * g + 1 := by
  simp [claims, numbers_length]; omega

theorem busy_mem {b : Ball n g} {p : Place b} (h : Busy b p) : b ∈ claims n g ∧ Claim b := by
  cases b <;> first
    | exact h.elim
    | exact ⟨by simp [claims, numbers_mem], trivial⟩

theorem highest {A : Type} (L : List A) (P : A → Prop) (r : A → Nat) :
    (∃ b, b ∈ L ∧ P b) → ∃ b, b ∈ L ∧ P b ∧ ∀ c, c ∈ L → P c → r c ≤ r b := by
  induction L with
  | nil => intro ⟨b, h, _⟩; cases h
  | cons a L ih =>
    intro ⟨b, hb, pb⟩
    by_cases h : ∃ b, b ∈ L ∧ P b
    · obtain ⟨m, hm, pm, best⟩ := ih h
      by_cases better : P a ∧ r m < r a
      · refine ⟨a, List.mem_cons_self _ _, better.1, fun c hc pc => ?_⟩
        rcases List.mem_cons.mp hc with e | hc
        · rw [e]; exact Nat.le_refl _
        · have := best c hc pc; omega
      · refine ⟨m, List.mem_cons_of_mem _ hm, pm, fun c hc pc => ?_⟩
        rcases List.mem_cons.mp hc with e | hc
        · subst e
          exact Nat.le_of_not_lt fun x => better ⟨pc, x⟩
        · exact best c hc pc
    · have e : b = a := by
        rcases List.mem_cons.mp hb with e | hb
        · exact e
        · exact absurd ⟨b, hb, pb⟩ h
      subst e
      refine ⟨b, List.mem_cons_self _ _, pb, fun c hc pc => ?_⟩
      rcases List.mem_cons.mp hc with e | hc
      · rw [e]; exact Nat.le_refl _
      · exact absurd ⟨c, hc, pc⟩ h

theorem fewer {A : Type} (L : List A) (p q : A → Bool) (le : ∀ x, q x = true → p x = true) :
    (L.filter q).length ≤ (L.filter p).length ∧
      ∀ b, b ∈ L → p b = true → q b = false → (L.filter q).length < (L.filter p).length := by
  induction L with
  | nil => exact ⟨Nat.le_refl _, fun b h => by cases h⟩
  | cons a L ih =>
    obtain ⟨i1, i2⟩ := ih
    constructor
    · by_cases qa : q a = true
      · rw [List.filter_cons_of_pos qa, List.filter_cons_of_pos (le a qa)]
        simpa using i1
      · rw [List.filter_cons_of_neg qa]
        by_cases pa : p a = true
        · rw [List.filter_cons_of_pos pa, List.length_cons]; omega
        · rw [List.filter_cons_of_neg pa]; exact i1
    · intro b hb pb qb
      by_cases qa : q a = true
      · rw [List.filter_cons_of_pos qa, List.filter_cons_of_pos (le a qa)]
        rcases List.mem_cons.mp hb with e | hb
        · rw [← e, qb] at qa; cases qa
        · simpa using i2 b hb pb qb
      · rw [List.filter_cons_of_neg qa]
        by_cases pa : p a = true
        · rw [List.filter_cons_of_pos pa, List.length_cons]; omega
        · rw [List.filter_cons_of_neg pa]
          rcases List.mem_cons.mp hb with e | hb
          · rw [e] at pb; exact absurd pb pa
          · exact i2 b hb pb qb

open Classical in
/-- **All claims can be taken back** in at most one move per claim ball, unless the flag is in the
middle. -/
theorem calm_down : ∀ (t : Nat) (σ : (machine K).State), (machine K).Legal σ →
    (σ .flag : Option Bool) ≠ none →
    ((claims n g).filter fun b => decide (Busy b (σ b))).length ≤ t →
    ∃ h, h ≤ t ∧ (machine K).Play (pass K) σ [] h (calm σ) := by
  intro t
  induction t with
  | zero =>
    intro σ l f c
    have : ∀ b, ¬ Busy b (σ b) := fun b h => by
      have m : b ∈ (claims n g).filter fun b => decide (Busy b (σ b)) :=
        List.mem_filter.mpr ⟨(busy_mem h).1, decide_eq_true h⟩
      have := List.length_pos_of_mem m
      omega
    rw [calm_of this]
    exact ⟨0, Nat.le_refl _, .rest l⟩
  | succ t ih =>
    intro σ l f c
    by_cases any : ∃ b, b ∈ claims n g ∧ Busy b (σ b)
    · obtain ⟨b, hb, bb, best⟩ := highest (claims n g) (fun b => Busy b (σ b)) (rank K) any
      have cb := (busy_mem bb).2
      let τ : (machine K).State := fun c => if c = b then calm σ c else σ c
      have τb : τ b = calm σ b := by simp [τ]
      have τo : ∀ c, c ≠ b → τ c = σ c := fun c h => by simp [τ, h]
      have lτ : (machine K).Legal τ := by
        intro d e ne h
        by_cases x : d = b
        · subst x
          rw [τb] at h
          exact not_busy_calm d (idle_first h cb)
        · rw [τo d x] at h
          by_cases y : e = b
          · subst y
            rw [τb] at h
            obtain ⟨h1, h2⟩ := idle_second h cb (not_busy_calm e) f
            have := best d (busy_mem h1).1 h1
            omega
          · rw [τo e y] at h
            exact l d e ne h
      have sm : calm τ = calm σ := by
        funext c
        have flat : ∀ c, ¬ Claim c → τ c = σ c := fun c h => τo c fun e => h (e ▸ cb)
        cases c with
        | bit s i => exact flat (.bit s i) id
        | lock s i => exact flat (.lock s i) id
        | flag => exact flat .flag id
        | on w => rfl
        | off w => rfl
        | relay i => rfl
      have fτ : (τ .flag : Option Bool) ≠ none := by
        rw [τo .flag (fun e => by rw [← e] at cb; exact cb)]; exact f
      have less := (fewer (claims n g) (fun b => decide (Busy b (σ b)))
        (fun b => decide (Busy b (τ b))) (fun c h => by
          have h := of_decide_eq_true h
          by_cases x : c = b
          · subst x; rw [τb] at h; exact absurd h (not_busy_calm c)
          · rw [τo c x] at h; exact decide_eq_true h)).2 b hb (decide_eq_true bb)
          (decide_eq_false (by rw [τb]; exact not_busy_calm b))
      obtain ⟨h, hh, p⟩ := ih τ lτ fτ (by omega)
      rw [sm] at p
      have tr : (machine K).track b (σ b) (τ b) := by
        rw [τb]
        cases b with
        | bit s i => exact cb.elim
        | lock s i => exact cb.elim
        | flag => exact cb.elim
        | on w =>
          show (σ (.on w) : Bool) ≠ false
          rw [show (σ (.on w) : Bool) = true from bb]; simp
        | off w => exact ⟨bb, .inr rfl⟩
        | relay i =>
          show (σ (.relay i) : Bool) ≠ false
          rw [show (σ (.relay i) : Bool) = true from bb]; simp
      have lab : pass K b (σ b) (τ b) = none := by
        cases b <;> first | exact cb.elim | rfl
      exact ⟨h + 1, by omega, .hidden ⟨l, lτ, τo, tr⟩ lab p⟩
    · have : ∀ b, ¬ Busy b (σ b) := fun b h => any ⟨b, (busy_mem h).1, h⟩
      rw [calm_of this]
      exact ⟨0, Nat.zero_le _, .rest l⟩

theorem calm_play {σ : (machine K).State} (l : (machine K).Legal σ)
    (f : (σ .flag : Option Bool) ≠ none) :
    ∃ h, h ≤ 6 * g + 1 ∧ (machine K).Play (pass K) σ [] h (calm σ) := by
  classical
  exact calm_down _ σ l f (Nat.le_trans (List.length_filter_le _ _)
    (Nat.le_of_eq claims_length))

/-! ### The covered picture can be rewritten -/

/-- A state without claims. -/
def quiet (K : Circuit n g) (b : Bool → Fin n → Option Bool) (k : Bool → Fin n → Bool)
    (f : Bool) : (machine K).State
  | .bit s i => b s i
  | .lock s i => k s i
  | .flag => some f
  | .on _ => false
  | .off _ => none
  | .relay _ => false

theorem quiet_legal {b : Bool → Fin n → Option Bool} {k : Bool → Fin n → Bool} {f : Bool}
    (h1 : ∀ s i, k s i = true → b s i ≠ none)
    (h2 : ∀ s (i j : Fin n), j.1 = i.1 + 1 → k s i = true → k s j = true)
    (h3 : ∀ i, k f i = true) : (machine K).Legal (quiet K b k f) := by
  intro c d _ h
  cases c with
  | bit s i => exact h.elim
  | lock s i =>
    cases d with
    | bit t j => obtain ⟨a, b, rfl, rfl⟩ := h; exact h1 _ _ a b
    | lock t j =>
      obtain ⟨a, b, rfl, e⟩ := h
      have : k t j = false := b
      rw [h2 _ _ _ e a] at this; cases this
    | flag => exact h
    | on w => exact h
    | off w => exact h
    | relay i => exact h
  | flag =>
    cases d with
    | lock s i =>
      obtain ⟨a, _, c⟩ := h
      have : s = f := by
        have c : some f ≠ some (!s) := c
        cases s <;> cases f <;> simp_all
      subst this
      have a : k s i = false := a
      rw [h3] at a; cases a
    | relay i => cases h.1
    | bit s i => exact h
    | flag => exact h
    | on w => exact h
    | off w => exact h
  | on w => cases d <;> first | exact h.elim | cases h.1
  | off w => cases d <;> first | exact h.elim | (obtain ⟨_, k, e, _⟩ := h; cases e)
  | relay w => cases d <;> first | exact h.elim | cases h.1

/-- The covered picture is unlocked and all its balls are in the middle. -/
def opened (K : Circuit n g) (s : Bool) (p : Pic n) : (machine K).State :=
  quiet K (fun u i => if u = s then some (p i) else none) (fun u _ => decide (u = s)) s

theorem open_up {σ : (machine K).State} (l : (machine K).Legal σ) {s : Bool}
    (f : (σ .flag : Option Bool) = some s) :
    ∃ h, h ≤ 2 * n ∧ (machine K).Play (pass K) (calm σ) [] h (opened K s (bits σ s)) := by
  have fs : (σ .flag : Option Bool) ≠ some (!s) := by rw [f]; cases s <;> simp
  have lk : ∀ i, σ (.lock s i) = true := locked l fs
  have known : ∀ i, σ (.bit s i) = some (bits σ s i) := bit_known l fs
  let b : Bool → Fin n → Option Bool := fun u i => σ (.bit u i)
  let k : Bool → Fin n → Bool := fun u i => σ (.lock u i)
  have h1 : ∀ u i, k u i = true → b u i ≠ none := fun u i a e =>
    l (.lock u i) (.bit u i) (by intro t; cases t) ⟨a, e, rfl, rfl⟩
  have h2 : ∀ u (i j : Fin n), j.1 = i.1 + 1 → k u i = true → k u j = true :=
    fun u i j e a => lock_next l e a
  -- first the locks, from the first to the last
  let k' : Nat → Bool → Fin n → Bool := fun t u i => if u = s then true else
    if i.1 < t then false else k u i
  have first := Machine.row (M := machine K) (S := pass K) (fun t => quiet K b (k' t) s) n
    (fun t _ => quiet_legal
      (fun u i a => by
        by_cases x : u = s
        · subst x; exact h1 u i (lk i)
        · simp only [k', x, if_false] at a
          split at a
          · cases a
          · exact h1 u i a)
      (fun u i j e a => by
        by_cases x : u = s
        · simp only [k', x, if_true]
        · simp only [k', x, if_false] at a ⊢
          split at a
          · cases a
          next y =>
            rw [if_neg (by omega)]
            exact h2 u i j e a)
      (fun i => by simp [k']))
    (fun t ht => by
      have other : ∀ u (i : Fin n), (u = s ∨ i ≠ ⟨t, ht⟩) → k' (t + 1) u i = k' t u i := by
        intro u i h
        by_cases x : u = s
        · simp only [k', x, if_true]
        · have y := h.resolve_left x
          have y : i.1 ≠ t := fun e => y (Fin.ext e)
          simp only [k', x, if_false]
          by_cases z : i.1 < t
          · rw [if_pos z, if_pos (by omega)]
          · rw [if_neg z, if_neg (by omega)]
      by_cases q : k' t (!s) ⟨t, ht⟩ = k' (t + 1) (!s) ⟨t, ht⟩
      · left
        have : k' t = k' (t + 1) := by
          funext u i
          by_cases x : u = s ∨ i ≠ ⟨t, ht⟩
          · exact (other u i x).symm
          · have x1 : u = !s := by
              have : ¬ u = s := fun e => x (.inl e)
              cases u <;> cases s <;> simp_all
            have x2 : i = ⟨t, ht⟩ := Classical.not_not.mp fun e => x (.inr e)
            rw [x1, x2]; exact q
        show quiet K b (k' t) s = quiet K b (k' (t + 1)) s
        rw [this]
      · right
        refine ⟨Ball.lock (!s) ⟨t, ht⟩, fun c nc => ?_, q, rfl⟩
        cases c with
        | lock u i =>
          refine other u i ?_
          by_cases x : u = s
          · exact .inl x
          · right; intro e; apply nc
            have : u = !s := by cases u <;> cases s <;> simp_all
            rw [this, e]
        | bit u i => rfl
        | flag => rfl
        | on w => rfl
        | off w => rfl
        | relay i => rfl))
  -- then the bits
  let b' : Nat → Bool → Fin n → Option Bool := fun t u i => if u = s then some (bits σ s i) else
    if i.1 < t then none else b u i
  have second := Machine.row (M := machine K) (S := pass K)
    (fun t => quiet K (b' t) (fun u _ => decide (u = s)) s) n
    (fun t _ => quiet_legal
      (fun u i a => by
        have : u = s := of_decide_eq_true a
        simp [b', this])
      (fun u i j _ a => a)
      (fun i => by simp))
    (fun t ht => by
      have other : ∀ u (i : Fin n), (u = s ∨ i ≠ ⟨t, ht⟩) → b' (t + 1) u i = b' t u i := by
        intro u i h
        by_cases x : u = s
        · simp only [b', x, if_true]
        · have y := h.resolve_left x
          have y : i.1 ≠ t := fun e => y (Fin.ext e)
          simp only [b', x, if_false]
          by_cases z : i.1 < t
          · rw [if_pos z, if_pos (by omega)]
          · rw [if_neg z, if_neg (by omega)]
      by_cases q : b' t (!s) ⟨t, ht⟩ = b' (t + 1) (!s) ⟨t, ht⟩
      · left
        have : b' t = b' (t + 1) := by
          funext u i
          by_cases x : u = s ∨ i ≠ ⟨t, ht⟩
          · exact (other u i x).symm
          · have x1 : u = !s := by
              have : ¬ u = s := fun e => x (.inl e)
              cases u <;> cases s <;> simp_all
            have x2 : i = ⟨t, ht⟩ := Classical.not_not.mp fun e => x (.inr e)
            rw [x1, x2]; exact q
        show quiet K (b' t) _ s = quiet K (b' (t + 1)) _ s
        rw [this]
      · right
        refine ⟨Ball.bit (!s) ⟨t, ht⟩, fun c nc => ?_, ⟨q, .inr ?_⟩, rfl⟩
        · cases c with
          | bit u i =>
            refine other u i ?_
            by_cases x : u = s
            · exact .inl x
            · right; intro e; apply nc
              have : u = !s := by cases u <;> cases s <;> simp_all
              rw [this, e]
          | lock u i => rfl
          | flag => rfl
          | on w => rfl
          | off w => rfl
          | relay i => rfl
        · show b' (t + 1) (!s) ⟨t, ht⟩ = none
          have : ¬ (!s) = s := by cases s <;> simp
          simp [b', this])
  have e0 : quiet K b (k' 0) s = calm σ := by
    funext c
    cases c with
    | bit u i => rfl
    | lock u i =>
      show k' 0 u i = k u i
      by_cases x : u = s
      · subst x; simp only [k', if_true]; exact (lk i).symm
      · simp [k', x]
    | flag => exact f.symm
    | on w => rfl
    | off w => rfl
    | relay i => rfl
  have e1 : k' n = fun u _ => decide (u = s) := by
    funext u i
    by_cases x : u = s
    · simp [k', x]
    · simp [k', x, i.2]
  have e2 : b' 0 = b := by
    funext u i
    by_cases x : u = s
    · subst x; simp only [b', if_true]; exact (known i).symm
    · simp [b', x]
  have e3 : b' n = fun u i => if u = s then some (bits σ s i) else none := by
    funext u i
    by_cases x : u = s
    · simp [b', x]
    · simp [b', x, i.2]
  simp only [e0, e1] at first
  simp only [e2, e3] at second
  obtain ⟨h, hh, p⟩ := first
  obtain ⟨h', hh', p'⟩ := second
  exact ⟨h + h', by omega, by simpa using p.trans p'⟩

end
end Whole
end MarbleLogic

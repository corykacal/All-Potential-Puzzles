-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairSolids
import OutSets

namespace EveryOutSet
open PairSolids OutSets

/-! ## The rules -/

variable {n : Nat}

/-- The hidden plates are `n` choosers, one for each part, and `2 ^ n` carriers, one for each set. -/
def who (i : Fin (n + 2 ^ n)) : Fin n ⊕ Fin (2 ^ n) :=
  if h : i.val < n then .inl ⟨i.val, h⟩ else .inr ⟨i.val - n, by have := i.isLt; omega⟩

def chooser (p : Fin n) : Fin (n + 2 ^ n) := ⟨p.val, by have := p.isLt; omega⟩
def carrier (g : Fin (2 ^ n)) : Fin (n + 2 ^ n) := ⟨n + g.val, by have := g.isLt; omega⟩

theorem who_chooser (p : Fin n) : who (chooser p) = .inl p := by
  unfold who chooser; rw [dif_pos p.isLt]

theorem who_carrier (g : Fin (2 ^ n)) : who (carrier g) = .inr g := by
  unfold who carrier
  rw [dif_neg (by dsimp only; omega)]
  exact congrArg _ (Fin.ext (by dsimp only; omega))

theorem chooser_of {i : Fin (n + 2 ^ n)} {p : Fin n} (h : who i = .inl p) : i = chooser p := by
  unfold who at h
  split at h
  · have h := Sum.inl.inj h; subst h; rfl
  · cases h

theorem carrier_of {i : Fin (n + 2 ^ n)} {g : Fin (2 ^ n)} (h : who i = .inr g) : i = carrier g := by
  unfold who at h
  split at h
  · cases h
  · have h := Sum.inr.inj h; subst h; exact Fin.ext (by simp [carrier]; omega)

/-- The places. A loose part has one place, just below the opening. The chooser of a part runs along a
corridor at height 1 and can go up by one at every set of the family that contains the part. A carrier
has an idle place `(0, 1)` and two places `(1, 1)` and `(1, 2)` in which it holds its set. -/
def spots (F : (Fin n → Prop) → Prop) : Part (n + 2 ^ n) n → Int → Int → Prop
  | .loose _, x, z => x = 0 ∧ z = 3
  | .hidden i, x, z => match who i with
    | .inl p => z = 1 ∨ z = 2 ∧ ∃ g : Fin (2 ^ n), x = 2 * (g.val + 1) ∧
        F (coded g.val) ∧ coded g.val p
    | .inr _ => x = 0 ∧ z = 1 ∨ x = 1 ∧ z = 1 ∨ x = 1 ∧ z = 2

/-- The forbidden relative places. A part cannot go out while its chooser is in the corridor. A chooser
can be up at a set only while the carrier of this set is not idle. A carrier that is not idle keeps
every part of its set exactly two places above itself. -/
def clashes : Fin (n + 2 ^ n) → Part (n + 2 ^ n) n → Int → Int → Prop := fun h q dx dz =>
  match who h, q with
  | .inl p, .loose p' => p = p' ∧ dz = -3
  | .inl _, .hidden k => match who k with
    | .inl _ => False
    | .inr g => dx = 2 * (g.val + 1) ∧ dz = 1
  | .inr g, .loose p => coded g.val p ∧ dx = 1 ∧ dz ≠ -2
  | .inr _, .hidden _ => False

/-- The rules for the family `F`. The window is `2 * 2 ^ n` wide and 3 high. -/
def rules (F : (Fin n → Prop) → Prop) : Rules (n + 2 ^ n) n where
  wide := 2 * 2 ^ n
  high := 3
  tall := by decide
  place := spots F
  clash := clashes

/-- A row of steps. Each of them moves a group by one place along `x` or `z`. -/
inductive Walk {m n : Nat} (R : Rules m n) (s : Part m n → Option Spot) :
    (Part m n → Option Spot) → Prop
  | start : Walk R s s
  | step {t u : Part m n → Option Spot} {dx dz : Int} {G : Part m n → Prop} : Walk R s t →
      dx.natAbs + dz.natAbs = 1 → R.Step dx dz G t u → Walk R s u

/-- All plates at home. The choosers and the carriers are at `(0, 1)`. -/
def start : Part (n + 2 ^ n) n → Option Spot
  | .loose _ => some ⟨0, 3⟩
  | .hidden _ => some ⟨0, 1⟩

/-! ## Nothing else gets out -/

/-- A step into a legal arrangement takes out whole sets of the family. -/
theorem out_whole {F : (Fin n → Prop) → Prop} {u : Part (n + 2 ^ n) n → Option Spot}
    (room : ∀ p a, u p = some a → (rules F).Room p a ∨ (rules F).Out p a) (ag : (rules F).Agree u)
    (hid : ∀ i, ∃ a, u (.hidden i) = some a) {p : Fin n} {b : Spot} (hb : u (.loose p) = some b)
    (out : (rules F).Out (.loose p) b) :
    ∃ g : Fin (2 ^ n), F (coded g.val) ∧ coded g.val p ∧
      ∀ q, coded g.val q → ∀ c, u (.loose q) = some c → (rules F).Out (.loose q) c := by
  obtain ⟨_, _, bz⟩ := out
  have bz : b.z = 4 := bz
  obtain ⟨a, ha⟩ := hid (chooser p)
  have ra := (room _ _ ha).resolve_right id
  have ra := ra.1
  simp only [rules, spots, who_chooser] at ra
  have c1 := ag (chooser p) (.loose p) a b (by simp) ha hb
  simp only [rules, clashes, who_chooser, true_and] at c1
  rcases ra with ra | ⟨az, g, ax, f, k⟩
  · exact absurd (by omega) (c1 (by omega))
  refine ⟨g, f, k, fun q kq c hc => ?_⟩
  obtain ⟨e, he⟩ := hid (carrier g)
  have re := ((room _ _ he).resolve_right id).1
  simp only [rules, spots, who_carrier] at re
  have c2 := ag (chooser p) (.hidden (carrier g)) a e
    (fun h => by
      have h := congrArg Fin.val (Part.hidden.inj h)
      have := p.isLt
      simp [chooser, carrier] at h; omega) ha he
  simp only [rules, clashes, who_chooser, who_carrier] at c2
  have c3 := ag (carrier g) (.loose p) e b (by simp) he hb
  simp only [rules, clashes, who_carrier] at c3
  have c4 := ag (carrier g) (.loose q) e c (by simp) he hc
  simp only [rules, clashes, who_carrier] at c4
  rcases re with ⟨ex, ez⟩ | ⟨ex, ez⟩ | ⟨ex, ez⟩
  · exact absurd ⟨by omega, by omega⟩ (c2 (by omega))
  · exact absurd ⟨k, by
      have := (room _ _ hb)
      rcases this with r | r
      · have := r.1.1; omega
      · have h0 := r.1; have := c3
        exact (show e.x - b.x = 1 from by
          have hb0 : b.x = 0 := by
            rcases room _ _ hb with r | r
            · exact r.1.1
            · exact Classical.byContradiction fun _ => by omega
          omega), by omega⟩ (c3 (by omega))
  · sorry
end EveryOutSet

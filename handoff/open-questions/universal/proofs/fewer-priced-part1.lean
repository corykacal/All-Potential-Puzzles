-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import OneBodyLoops

namespace OneBodyPrices
open OneBodyLoops

/-! ## Readings and their travel -/

section Travel

variable {R : Type} [Fld R] {ι : Type}

open Classical in
/-- The distance between two numbers. -/
noncomputable def gap (a b : R) : R := if a ≤ b then b - a else a - b

theorem gap_ge (a b : R) : a - b ≤ gap a b ∧ b - a ≤ gap a b := by
  unfold gap
  by_cases h : a ≤ b
  · rw [if_pos h]; exact ⟨by lin only [h], le_refl _⟩
  · rw [if_neg h]; have h' := le_of_lt (not_le h); exact ⟨le_refl _, by lin only [h']⟩

theorem gap_le {a b c : R} (h1 : a - b ≤ c) (h2 : b - a ≤ c) : gap a b ≤ c := by
  unfold gap
  by_cases h : a ≤ b
  · rw [if_pos h]; exact h2
  · rw [if_neg h]; exact h1

theorem gap_nonneg (a b : R) : 0 ≤ gap a b := by
  have h := gap_ge a b
  lin only [h.1, h.2]

/-- `M` is a list of stops on the segment from `P` to `Q`, in order, and ends at `Q`. -/
def Cut : (ι → R) → List (ι → R) → (ι → R) → Prop
  | P, [], Q => P = Q
  | P, X :: M, Q => In3 P Q Q X ∧ Cut X M Q

/-- The play `M` has the same track as `L` and makes more stops. -/
inductive Fine : (ι → R) → List (ι → R) → List (ι → R) → Prop
  | nil (P : ι → R) : Fine P [] []
  | cons {P X : ι → R} {A L M : List (ι → R)} : Cut P A X → Fine X L M → Fine P (X :: L) (A ++ M)

/-- How much two readings move from stop to stop. -/
noncomputable def pay (g h : (ι → R) → R) : (ι → R) → List (ι → R) → R
  | _, [] => 0
  | P, X :: L => gap (g P) (g X) + gap (h P) (h X) + pay g h X L

theorem in3_seg {P Q X : ι → R} : In3 P Q Q X ↔ ∃ a b : R, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ X = mix a b P Q := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, e, rfl⟩
    refine ⟨a, b + c, ha, by lin only [hb, hc], by lin only [e], ?_⟩
    funext i; simp only [mix, mix3]; ring
  · rintro ⟨a, b, ha, hb, e, rfl⟩
    exact in3_12 P Q Q ha hb e

theorem cut_append_aux {P X Y Q : ι → R} (h : In3 P Q Q X) (k : In3 P X X Y) :
    In3 P Q Q Y ∧ In3 Y Q Q X := by
  obtain ⟨a, b, ha, hb, e, rfl⟩ := in3_seg.mp h
  obtain ⟨c, d, hc, hd, f, rfl⟩ := in3_seg.mp k
  have m1 := mul_nonneg hd ha
  have m2 := mul_nonneg hd hb
  refine ⟨in3_seg.mpr ⟨c + d * a, d * b, by lin only [hc, m1], m2, ?_, ?_⟩, ?_⟩
  · lin only [mulEQ e d, f]
  · funext i; simp only [mix]; ring
  · -- `X = s Y + t Q` with `s (c + d a) = a`
    have pos : 0 ≤ c + d * a := by lin only [hc, m1]
    rcases lt_or_ge 0 (c + d * a) with z | z
    · have i' := Fld.mul_inv' (c + d * a) (fun k => ne_of_lt z k.symm)
      have iz := le_of_lt (inv_pos z)
      have hab : c * b = (c + d * a) - a := by
        have e' : b = 1 - a := by lin only [e]
        have f' : d = 1 - c := by lin only [f]
        subst e' f'; ring
      refine in3_seg.mpr ⟨a * Fld.inv (c + d * a), c * b * Fld.inv (c + d * a), mul_nonneg ha iz,
        mul_nonneg (mul_nonneg hc hb) iz, ?_, ?_⟩
      · rw [hab]; lin only [i']
      · funext i; simp only [mix]
        have g1 : a * Fld.inv (c + d * a) * (c * P i + d * (a * P i + b * Q i)) + c * b * Fld.inv (c + d * a) * Q i =
            a * P i * ((c + d * a) * Fld.inv (c + d * a)) + b * Q i * ((c + d * a) * Fld.inv (c + d * a)) := by ring
        rw [g1, i']; ring
    · have c0 : c = 0 := Num.le_antisymm' _ _ (by lin only [z, m1]) hc
      have d1 : d = 1 := by lin only [f, c0]
      subst c0 d1
      have a0 : a = 0 := Num.le_antisymm' _ _ (by lin only [z]) ha
      have b1 : b = 1 := by lin only [e, a0]
      subst a0 b1
      have q : mix (0:R) 1 P Q = Q := by funext i; simp only [mix]; ring
      rw [q]
      exact in3_snd _ _ _

theorem cut_append {Q : ι → R} {M : List (ι → R)} : ∀ (A : List (ι → R)) {P X : ι → R}, In3 P Q Q X →
    Cut P A X → Cut X M Q → Cut P (A ++ M) Q
  | [], P, X, _, k, m => by
    have e : P = X := k
    subst e; exact m
  | Y :: A, P, X, h, k, m => by
    have u := cut_append_aux h k.1
    exact ⟨u.1, cut_append A u.2 k.2 m⟩

theorem cut_self (P Q : ι → R) : Cut P [Q] Q := ⟨in3_snd _ _ _, rfl⟩

theorem cut_end {Q : ι → R} (g h : (ι → R) → R) (M : List (ι → R)) : ∀ (A : List (ι → R)) {P : ι → R}, Cut P A Q →
    pay g h P (A ++ M) = pay g h P A + pay g h Q M
  | [], P, k => by
    have e : P = Q := k
    subst e; exact (zero_add _).symm
  | Y :: A, P, k => by
    show gap _ _ + gap _ _ + pay g h Y (A ++ M) = gap _ _ + gap _ _ + pay g h Y A + pay g h Q M
    rw [cut_end g h M A k.2]; ring

end Travel

end OneBodyPrices

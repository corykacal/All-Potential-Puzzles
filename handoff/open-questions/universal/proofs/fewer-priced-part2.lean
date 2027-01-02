-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import P1

namespace OneBodyPrices
open OneBodyLoops

/-! ## Words and their shortest length -/

section Words

variable {G : Type} [Grp G]

/-- A word is a list of rooms, each with a direction. `true` is from left to right. -/
abbrev Word := List (Bool × Nat)

/-- The group element of one letter. -/
def letter (x : Nat → G) (l : Bool × Nat) : G := if l.1 then x l.2 else (x l.2)⁻¹

/-- The group element of a word. -/
def spell (x : Nat → G) : Word → G
  | [] => 1
  | l :: w => letter x l * spell x w

/-- The word only uses the rooms `0, ..., n-1`. -/
def Uses (n : Nat) (w : Word) : Prop := ∀ l ∈ w, l.2 < n

theorem spell_append (x : Nat → G) (v : Word) : ∀ w : Word, spell x (w ++ v) = spell x w * spell x v
  | [] => (Grp.one_mul _).symm
  | l :: w => by
    show letter x l * spell x (w ++ v) = letter x l * spell x w * spell x v
    rw [spell_append x v w, Grp.mul_assoc]

theorem exists_least {Q : Nat → Prop} (h : ∃ k, Q k) : ∃ k, Q k ∧ ∀ i, Q i → k ≤ i := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | _ k ih =>
    by_cases u : ∃ i, i < k ∧ Q i
    · obtain ⟨i, hi, q⟩ := u; exact ih i hi q
    · exact ⟨k, hk, fun i q => Nat.le_of_not_lt fun hi => u ⟨i, hi, q⟩⟩

/-- Some word with `k` letters spells `g`. -/
def Spelled (n : Nat) (x : Nat → G) (g : G) (k : Nat) : Prop := ∃ w : Word, Uses n w ∧ w.length = k ∧ spell x w = g

open Classical in
/-- The least number of letters of a word that spells `g`. It is `0` if there is none. -/
noncomputable def norm (n : Nat) (x : Nat → G) (g : G) : Nat :=
  if h : ∃ k, Spelled n x g k then Classical.choose (exists_least h) else 0

theorem norm_le {n : Nat} {x : Nat → G} {w : Word} (h : Uses n w) : norm n x (spell x w) ≤ w.length := by
  have e : ∃ k, Spelled n x (spell x w) k := ⟨_, w, h, rfl, rfl⟩
  unfold norm
  rw [dif_pos e]
  exact (Classical.choose_spec (exists_least e)).2 _ ⟨w, h, rfl, rfl⟩

theorem norm_word {n : Nat} {x : Nat → G} {g : G} (h : ∃ w, Uses n w ∧ spell x w = g) :
    ∃ w, Uses n w ∧ w.length = norm n x g ∧ spell x w = g := by
  obtain ⟨w, hw, e⟩ := h
  have e : ∃ k, Spelled n x g k := ⟨_, w, hw, rfl, e⟩
  unfold norm
  rw [dif_pos e]
  exact (Classical.choose_spec (exists_least e)).1

theorem norm_one (n : Nat) (x : Nat → G) : norm n x 1 = 0 := by
  have h := norm_le (n := n) (x := x) (w := []) (fun _ h => (List.not_mem_nil _ h).elim)
  exact Nat.le_zero.mp h

theorem norm_letter {n : Nat} {x : Nat → G} (g : G) (l : Bool × Nat) (hl : l.2 < n) :
    norm n x (g * letter x l) ≤ norm n x g + 1 := by
  by_cases h : ∃ w, Uses n w ∧ spell x w = g
  · obtain ⟨w, hw, k, e⟩ := norm_word h
    have a := norm_le (n := n) (x := x) (w := w ++ [l]) (by
      intro l' h'
      rcases List.mem_append.mp h' with h' | h'
      · exact hw l' h'
      · rw [List.mem_singleton.mp h']; exact hl)
    rw [spell_append, e, List.length_append, k] at a
    have b : spell x [l] = letter x l := Grp.mul_one _
    rw [b] at a; exact a
  · have h' : ¬ ∃ k, Spelled n x (g * letter x l) k := by
      rintro ⟨_, w, hw, _, e⟩
      refine h ⟨w ++ [(!l.1, l.2)], ?_, ?_⟩
      · intro l' h'
        rcases List.mem_append.mp h' with h' | h'
        · exact hw l' h'
        · rw [List.mem_singleton.mp h']; exact hl
      · rw [spell_append, e]
        show g * letter x l * (letter x (!l.1, l.2) * 1) = g
        obtain ⟨b, p⟩ := l
        cases b <;> (simp [letter]; grp)
    unfold norm
    rw [dif_neg h']; exact Nat.zero_le _

theorem norm_room {n : Nat} {x : Nat → G} (g : G) {p : Nat} (hp : p < n) :
    norm n x (g * x p) ≤ norm n x g + 1 ∧ norm n x g ≤ norm n x (g * x p) + 1 := by
  refine ⟨norm_letter g (true, p) hp, ?_⟩
  have a := norm_letter (x := x) (g * x p) (false, p) hp
  have e : g * x p * letter x (false, p) = g := by
    show g * x p * (x p)⁻¹ = g
    grp
  rwa [e] at a

end Words


section Steps

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat}

/-- A number for each group element that changes by at most one per room. -/
def Slow (n : Nat) (x : Nat → G) (ν : G → R) : Prop := ∀ g p, p < n → ν (g * x p) ≤ ν g + 1 ∧ ν g ≤ ν (g * x p) + 1

theorem norm_slow (n : Nat) (x : Nat → G) : Slow n x fun g => (nat (norm n x g) : R) := by
  intro g p hp
  have h := norm_room (x := x) g hp
  constructor
  · have a := nat_le (R := R) h.1
    rw [nat_succ] at a; exact a
  · have a := nat_le (R := R) h.2
    rw [nat_succ] at a; exact a

open Classical in
theorem slow_pr {x : Nat → G} {ν : G → R} (h : Slow n x ν) (g : G) (c : Nat → Prop) :
    ∀ k, k ≤ n → gap (ν (g * pr x c k)) (ν g) ≤ nat k
  | 0, _ => by
    have e : pr x c 0 = 1 := rfl
    rw [e, Grp.mul_one]
    exact gap_le (by lin only [nat_zero (R := R)]) (by lin only [nat_zero (R := R)])
  | k+1, hk => by
    have a := gap_ge (ν (g * pr x c k)) (ν g)
    have b := slow_pr h g c k (Nat.le_of_succ_le hk)
    have z := zero_le_one (R := R)
    rw [nat_succ]
    have e : pr x c (k+1) = pr x c k * (if c k then x k else 1) := rfl
    rw [e]
    by_cases u : c k
    · rw [if_pos u, ← Grp.mul_assoc]
      have s := h (g * pr x c k) k hk
      exact gap_le (by lin only [a.1, b, s.1]) (by lin only [a.2, b, s.2])
    · rw [if_neg u, Grp.mul_one]
      lin only [b, z]

end Steps

end OneBodyPrices

-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
-- PARTIAL. Accepted by Lean: the readings and their travel, words, the two readings of the pose and the pieces of the lower half up to
-- `roof_step`. Missing: the bound for the whole room and the theorem on least travel. See README.md in this handoff folder.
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

namespace OneBodyPrices
open OneBodyLoops

/-! ## The two readings -/

section Readings

variable {R : Type} [Fld R] {n m : Nat}

open Classical in
noncomputable def mn (a b : R) : R := if a ≤ b then a else b
open Classical in
noncomputable def mx (a b : R) : R := if a ≤ b then b else a

theorem mn_left {a b : R} (h : a ≤ b) : mn a b = a := if_pos h
theorem mn_right {a b : R} (h : b ≤ a) : mn a b = b := by
  unfold mn
  by_cases k : a ≤ b
  · rw [if_pos k]; exact Num.le_antisymm' _ _ k h
  · rw [if_neg k]
theorem mx_right {a b : R} (h : a ≤ b) : mx a b = b := if_pos h
theorem mx_left {a b : R} (h : b ≤ a) : mx a b = a := by
  unfold mx
  by_cases k : a ≤ b
  · rw [if_pos k]; exact Num.le_antisymm' _ _ h k
  · rw [if_neg k]

/-- The line `x = t` meets room `p`. -/
def InRoom (m p : Nat) (t : R) : Prop := nat (col m 0 p) ≤ t ∧ t ≤ nat (col m (m+1) p)

open Classical in
/-- The room that the line `x = t` meets, or `n` if it meets none. -/
noncomputable def roomAt (n m : Nat) (t : R) : Nat :=
  if h : ∃ p, p < n ∧ InRoom m p t then Classical.choose h else n

theorem roomAt_eq {p : Nat} {t : R} (hp : p < n) (h : InRoom m p t) : roomAt n m t = p := by
  have e : ∃ p, p < n ∧ InRoom m p t := ⟨p, hp, h⟩
  unfold roomAt
  rw [dif_pos e]
  have c := (Classical.choose_spec e).2
  exact same_room c.1 c.2 h.1 h.2

theorem roomAt_none {t : R} (h : ∀ p, p < n → ¬ InRoom m p t) : roomAt n m t = n :=
  dif_neg fun ⟨p, hp, k⟩ => h p hp k

/-- How far the line `x = t` has come through its room, from `0` to `1`. -/
noncomputable def part (n m : Nat) (t : R) : R := (t - nat (col m 0 (roomAt n m t))) * Fld.inv (nat (m+1))

open Classical in
/-- The distance to the nearer end of the room, where the room has width one. It is `0` between the rooms. -/
noncomputable def tent (n m : Nat) (t : R) : R := if roomAt n m t < n then mn (part n m t) (1 - part n m t) else 0

/-- The first reading. It only uses the point `(x, y)` on the floor plan. -/
noncomputable def side (n m : Nat) (P : Co → R) : R := mn (tent n m (P .x)) (mx 0 (P .y))

/-- The share of the switch: `0` while `d` is clearly below one half and `1` from one half on. -/
noncomputable def share (m : Nat) (d : R) : R := mx 0 (mn 1 (1 - 4 * ((nat m + 1) * (nat m + 1)) * (1 - 2 * d)))

/-- The second reading. It only uses the height. -/
noncomputable def lift' (m : Nat) (N : R) (P : Co → R) : R := N * share m (P .d)

theorem share_bounds (d : R) : 0 ≤ share m d ∧ share m d ≤ 1 := by
  have z := zero_le_one (R := R)
  unfold share
  rcases Num.le_total' (1 : R) (1 - 4 * ((nat m + 1) * (nat m + 1)) * (1 - 2 * d)) with h | h
  · rw [mn_left h, mx_right z]; exact ⟨z, le_refl _⟩
  · rw [mn_right h]
    rcases Num.le_total' (0 : R) (1 - 4 * ((nat m + 1) * (nat m + 1)) * (1 - 2 * d)) with k | k
    · rw [mx_right k]; exact ⟨k, h⟩
    · rw [mx_left k]; exact ⟨le_refl _, z⟩

theorem share_high {d : R} (h : half 1 ≤ d) : share m d = 1 := by
  have z := zero_le_one (R := R)
  have t := two_half (1 : R)
  have w := mul_nonneg (mul_nonneg (add_le' (nat_nonneg (R := R) m) z) (add_le' (nat_nonneg (R := R) m) z)) (show 0 ≤ 2 * d - 1 by lin only [t, h])
  unfold share
  rw [mn_left (by lin only [w]), mx_right z]
where
  add_le' {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by lin only [ha, hb]

theorem share_pos {d : R} (h : 0 < share m d) : 4 * ((nat m + 1) * (nat m + 1)) * (1 - 2 * d) < 1 := by
  rcases lt_or_ge (4 * ((nat m + 1) * (nat m + 1)) * (1 - 2 * d)) 1 with k | k
  · exact k
  · have z := zero_le_one (R := R)
    have e : share m d = 0 := by
      unfold share
      rw [mn_right (by lin only [k, z]), mx_left (by lin only [k])]
    rw [e] at h; exact (lt_irrefl _ h).elim

theorem pos_of_share {d : R} (h : 0 < share m d) : 0 < d := by
  have a := share_pos h
  have b := nat_nonneg (R := R) m
  have z := zero_lt_one (R := R)
  have bb := mul_nonneg b b
  rcases lt_or_ge 0 d with k | k
  · exact k
  · have c1 := mul_nonneg b (show 0 ≤ -d by lin only [k])
    have c2 := mul_nonneg bb (show 0 ≤ -d by lin only [k])
    exact (show False by lin only [a, b, bb, c1, c2, k, z]).elim

end Readings


/-! ## The potential

Fix a slow number `ν` on the group. The potential of a position and a group element is a number
that changes along a step by at most the travel of the two readings. -/

section Potential

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}

open Classical in
/-- The potential in the lower half without the share of the switch. Along the roof of a room
it goes straight from one end to the other. -/
noncomputable def base (n m : Nat) (x : Nat → G) (ν : G → R) (P : Co → R) (g : G) : R :=
  if P .y = 1 ∧ roomAt n m (P .x) < n then
    (1 - part n m (P .x)) * ν (g * (if nat (col m 0 (roomAt n m (P .x))) < P .x then x (roomAt n m (P .x)) else 1)⁻¹) +
      part n m (P .x) * ν (g * (if nat (col m 0 (roomAt n m (P .x))) < P .x then x (roomAt n m (P .x)) else 1)⁻¹ * x (roomAt n m (P .x)))
  else ν g

open Classical in
/-- The potential. -/
noncomputable def pot (n m : Nat) (S : Nat → Nat → Bool) (x : Nat → G) (ν : G → R) (P : Co → R) (g : G) : R :=
  if Low P then (1 - share m (P .d)) * base n m x ν P g + share m (P .d) * ν (g * (count n m S x P P)⁻¹) else ν g

open Classical in
/-- What one convex piece has to satisfy. -/
theorem piece_step {x : Nat → G} {ν : G → R} {N : R} (hN : nat n ≤ N) {A : (Co → R) → Prop} (f : (Co → R) → G) (B : (Co → R) → G → R)
    (one : ∀ P Q, A P → A Q → Low P → Low Q →
      (f P)⁻¹ * f Q = if P .y = 1 ∧ Q .y = 1 then (roofs n m x P)⁻¹ * roofs n m x Q else 1)
    (two : ∀ P Q, A P → A Q → Low P → 0 < share m (Q .d) → count n m S x P Q = f P)
    (same : ∀ P g, A P → base n m x ν P (g * f P) = B P g)
    (near : ∀ P g, A P → gap (B P g) (ν g) ≤ nat n)
    {P Q : Co → R} (hP : A P) (hQ : A Q) (flat : ∀ g, gap (B P g) (B Q g) ≤ gap (side n m P) (side n m Q)) (g : G) :
    gap (pot n m S x ν P g) (pot n m S x ν Q (g * rough n m S x P Q)) ≤
      gap (side n m P) (side n m Q) + gap (lift' m N P) (lift' m N Q) := by
  have high : ∀ {Q : Co → R}, ¬ Low Q → share m (Q .d) = 1 := fun q => share_high (Classical.byContradiction q)
  have key : rough n m S x P Q = (if Low P then f P else 1)⁻¹ * (if Low Q then f Q else 1) := by
    unfold rough
    by_cases p : Low P
    · by_cases q : Low Q
      · rw [if_pos p, if_pos q, if_pos p, if_pos q, one P Q hP hQ p q]
      · rw [if_pos p, if_neg q, if_pos p, if_neg q, two P Q hP hQ p (by rw [high q]; exact zero_lt_one)]; exact (Grp.mul_one _).symm
    · by_cases q : Low Q
      · rw [if_neg p, if_pos q, if_neg p, if_pos q, two Q P hQ hP q (by rw [high p]; exact zero_lt_one)]; grp
      · rw [if_neg p, if_neg q, if_neg p, if_neg q]; grp
  have val : ∀ T g, A T → pot n m S x ν T (g * (if Low T then f T else 1)) =
      (1 - share m (T .d)) * B T g + share m (T .d) * ν g := by
    intro T g hT
    unfold pot
    by_cases q : Low T
    · rw [if_pos q, if_pos q, same T g hT]
      rcases lt_or_ge 0 (share m (T .d)) with s | s
      · rw [two T T hT hT q s]
        have e : g * f T * (f T)⁻¹ = g := by grp
        rw [e]
      · have e : share m (T .d) = 0 := Num.le_antisymm' _ _ s (share_bounds _).1
        rw [e]; ring
    · rw [if_neg q, if_neg q, high q, Grp.mul_one]; ring
  have e1 : g = g * (if Low P then f P else 1)⁻¹ * (if Low P then f P else 1) := by grp
  have e2 : g * rough n m S x P Q = g * (if Low P then f P else 1)⁻¹ * (if Low Q then f Q else 1) := by rw [key]; grp
  rw [e2, show pot n m S x ν P g = pot n m S x ν P (g * (if Low P then f P else 1)⁻¹ * (if Low P then f P else 1)) from congrArg _ e1]
  generalize g * (if Low P then f P else 1)⁻¹ = h
  rw [val P h hP, val Q h hQ]
  have s1 := share_bounds (m := m) (P .d)
  have a := gap_ge (B P h) (B Q h)
  have b := flat h
  have c := gap_ge (B Q h) (ν h)
  have d := near Q h hQ
  have G1 : ∀ s s' : R, N * gap s s' ≤ gap (N * s) (N * s') := by
    intro s s'
    have k := gap_ge (N * s) (N * s')
    unfold gap at k ⊢
    by_cases u : s ≤ s'
    · rw [if_pos u]; lin only [k.2]
    · rw [if_neg u]; lin only [k.1]
  have l := G1 (share m (P .d)) (share m (Q .d))
  have r := gap_ge (share m (P .d)) (share m (Q .d))
  have r0 := gap_nonneg (share m (P .d)) (share m (Q .d))
  have q0 := gap_nonneg (B P h) (B Q h)
  have p1 := mul_nonneg (sub_nonneg hN) r0
  unfold lift'
  generalize share m (P .d) = s at *
  generalize share m (Q .d) = s' at *
  generalize B P h = u at *
  generalize B Q h = u' at *
  generalize ν h = v at *
  have w1 := mul_nonneg (sub_nonneg s1.2) (sub_nonneg a.1)
  have w2 := mul_nonneg (sub_nonneg s1.2) (sub_nonneg a.2)
  have w3 := mul_nonneg s1.1 q0
  have y1 := mul_nonneg (sub_nonneg r.1) (show 0 ≤ nat n - (u' - v) by lin only [c.1, d])
  have y2 := mul_nonneg (sub_nonneg r.2) (show 0 ≤ nat n + (u' - v) by lin only [c.2, d])
  have y3 := mul_nonneg (sub_nonneg r.1) (show 0 ≤ nat n + (u' - v) by lin only [c.2, d])
  have y4 := mul_nonneg (sub_nonneg r.2) (show 0 ≤ nat n - (u' - v) by lin only [c.1, d])
  exact gap_le (by lin only [w1, w3, y1, y2, b, l, p1]) (by lin only [w2, w3, y3, y4, b, l, p1])

end Potential

end OneBodyPrices

namespace OneBodyPrices
open OneBodyLoops

/-! ## The pieces of the lower half -/

section Pieces

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}

/-- Only the page of the second position counts. -/
theorem count_page' {x : Nat → G} {j : Nat} (hj : j ≤ m) {P Q : Co → R} (h : OfPage j Q) (d : 0 < share m (Q .d)) :
    count n m S x P Q = pr x (fun q => S j q = true ∧ ¬ P .y = bottom m ∧
      ((P .y = 1 ∧ nat (col m 0 q) < P .x) ∨ (¬ P .y = 1 ∧ 2 * nat (col m j q) + 1 < 2 * Q .x))) n := by
  apply pr_congr
  intro q _
  constructor
  · rintro ⟨i, _, h', r⟩
    have e := ofPage_one h' h (pos_of_share d)
    subst e; exact r
  · intro r; exact ⟨j, hj, h, r⟩

/-- No free position lies on the middle line of an open window while the switch is moving. -/
theorem no_center' {j q : Nat} (hj : j ≤ m) (hq : q < n) (hS : S j q = true) {Q : Co → R} (f : Free n m S Q) (h : OfPage j Q)
    (d : Q .d ≤ half 1) (sh : 0 < share m (Q .d)) (y0 : Q .y ≤ 0) (y1 : bottom m + 1 ≤ Q .y) :
    ¬ 2 * Q .x = 2 * nat (col m j q) + 1 := by
  intro c
  have hh := half_half (R := R)
  have z := zero_lt_one (R := R)
  have pos := pos_of_share sh
  rcases free_pt f with ⟨x, y, e, _⟩ | ⟨i, x, y, t, _, t0, _, e, _, r⟩
  · have e' : Q .d = 0 := congrFun (e j) .d
    exact ne_of_lt pos e'.symm
  · have e1 : Q .x = x := congrFun e .x
    have e2 : Q .y = y := congrFun e .y
    have e3 : Q .d = t := congrFun e .d
    have k : i = j := ofPage_one (by rw [e]; rfl) h (by rw [e3]; exact t0)
    subst k
    rw [e1] at c; rw [e2] at y0 y1; rw [e3] at d sh
    have hp := half_pos (R := R)
    rcases r with r | ⟨w, nh⟩
    · exact (show False by lin only [r, hh, z, d, hp]).elim
    · have cl : nat (col m i q) < x := by lin only [c, z]
      have cr : x < nat (col m i q) + 1 := by lin only [c, z]
      have u : y = ceil m (col m i q) x := by
        rcases wall_cases w with ⟨_, _, b⟩ | ⟨b | b, _, _⟩ | ⟨a, _, l, r, b⟩ | ⟨p, _, _, _, _, _, b | b | b⟩
        · exact (show False by lin only [b, y1, z]).elim
        · rw [b] at c
          exact (show False by lin only [c, nat_nonneg (R := R) (col m i q), z]).elim
        · exact (odd_even (R := R) (a := col m i q) (b := n*(m+2)+1) (by rw [nat_succ]; lin only [c, b])).elim
        · rw [← one_column l r cl cr]; exact b
        · exact (odd_even (R := R) (a := col m i q) (b := col m 0 p) (by lin only [c, b])).elim
        · exact (odd_even (R := R) (a := col m i q) (b := col m (m+1) p) (by lin only [c, b])).elim
        · exact (show False by lin only [b, y0, z]).elim
      have st := step_height (R := R) (m := m) (p := q) hj 1 x
      have u' : y + nat i * nat i = 0 := by
        rw [u]; unfold ceil; rw [st]
        have v : 2 * x - (2 * nat (col m i q) + 1) * 1 = 0 := by lin only [c]
        rw [v]; ring
      refine nh q hq hS ?_
      have v1 : 2 * x - (2 * nat (col m i q) + 1) * 1 = 0 := by lin only [c]
      have v2 : 0 ≤ 1 - 2 * t := by lin only [two_half (1 : R), d]
      have v3 : y + nat i * nat i * 1 = 0 := by lin only [u']
      have v4 := share_pos sh
      have i0 := nat_nonneg (R := R) i
      have im := nat_le (R := R) hj
      have m0 := nat_nonneg (R := R) m
      have a1 : 8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m i q) + 1) * 1) + 2 * nat i * (1 - 2 * t) = 2 * nat i * (1 - 2 * t) := by
        rw [v1]; ring
      have a2 : 2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat i * nat i * 1) + 1 - 2 * t = 1 - 2 * t := by
        rw [v3]; ring
      have b1 := mul_nonneg i0 v2
      have b2 := mul_nonneg m0 b1
      have b3 := mul_nonneg (sub_nonneg im) v2
      have b4 := mul_nonneg m0 b3
      have b5 := mul_nonneg m0 v2
      have b6 := mul_nonneg m0 b5
      refine ⟨?_, ?_, u, ?_, ?_, ?_, ?_, ?_⟩
      · show nat (col m i q) * 1 ≤ x; lin only [le_of_lt cl]
      · show x ≤ (nat (col m i q) + 1) * 1; lin only [le_of_lt cr]
      · show 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m i q) + 1) * 1) + 2 * nat i * (1 - 2 * t)) < 2 * 1
        rw [a1]; lin only [v4, b1, b2, b3, b4, b5, b6, v2, z]
      · show -(2 * 1) < 4 * (nat m + 1) * (8 * ((nat m + 1) * (nat m + 1)) * (2 * x - (2 * nat (col m i q) + 1) * 1) + 2 * nat i * (1 - 2 * t))
        rw [a1]; lin only [b1, b2, z]
      · show 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat i * nat i * 1) + 1 - 2 * t) < 2 * 1
        rw [a2]; lin only [v4, b5, b6, v2, z]
      · show -(2 * 1) < 4 * (nat m + 1) * (2 * (8 * ((nat m + 1) * (nat m + 1))) * (y + nat i * nat i * 1) + 1 - 2 * t)
        rw [a2]; lin only [b5, v2, z]
      · show 2 * (8 * ((nat m + 1) * (nat m + 1))) * (4 * (nat m + 1)) * t < (8 * ((nat m + 1) * (nat m + 1)) * (4 * (nat m + 1)) + 2) * 1
        have b7 := mul_nonneg m0 b6
        lin only [b5, b6, b7, v2, z]

open Classical in
/-- A piece on which the potential does not see the roofs. The value `v` is the count of the piece. -/
theorem flat_step {x : Nat → G} {ν : G → R} {N : R} (hν : Slow n x ν) (hN : nat n ≤ N) {A : (Co → R) → Prop} (c : Nat → Prop)
    (one : ∀ P Q, A P → A Q → P .y = 1 → Q .y = 1 → P .x = Q .x)
    (two : ∀ P Q, A P → A Q → Low P → 0 < share m (Q .d) → count n m S x P Q = pr x c n)
    (same : ∀ P g, A P → base n m x ν P g = ν g) {P Q : Co → R} (hP : A P) (hQ : A Q) (g : G) :
    gap (pot n m S x ν P g) (pot n m S x ν Q (g * rough n m S x P Q)) ≤
      gap (side n m P) (side n m Q) + gap (lift' m N P) (lift' m N Q) := by
  refine piece_step hN (A := A) (fun _ => pr x c n) (fun _ g => ν (g * pr x c n)) (fun P Q hP hQ _ _ => ?_) two
    (fun P g hP => same P _ hP) (fun P g _ => slow_pr hν g c n (Nat.le_refl _)) hP hQ (fun g => ?_) g
  · by_cases h : P .y = 1 ∧ Q .y = 1
    · rw [if_pos h]
      have e : roofs n m x P = roofs n m x Q := by unfold roofs; rw [one P Q hP hQ h.1 h.2]
      rw [e]; grp
    · rw [if_neg h]; grp
  · exact Num.le_trans' _ _ _ (gap_le (by lin only []) (by lin only [])) (gap_nonneg _ _)

theorem base_low {x : Nat → G} {ν : G → R} {P : Co → R} (h : ¬ P .y = 1) (g : G) : base n m x ν P g = ν g :=
  if_neg fun k => h k.1

theorem base_none {x : Nat → G} {ν : G → R} {P : Co → R} (h : ∀ p, p < n → ¬ InRoom m p (P .x)) (g : G) :
    base n m x ν P g = ν g := by
  refine if_neg fun k => ?_
  rw [roomAt_none h] at k
  exact Nat.lt_irrefl _ k.2

theorem width (p : Nat) : (nat (col m (m+1) p) : R) = nat (col m 0 p) + nat (m+1) := by
  have e : col m (m+1) p = col m 0 p + (m+1) := by unfold col; omega
  rw [e, nat_add]

theorem inv_width : nat (m+1) * Fld.inv (nat (m+1)) = (1 : R) := Fld.mul_inv' _ (fun k => ne_of_lt (nat_pos m) k.symm)

theorem col_ne {p : Nat} : (nat (col m 0 p) : R) < nat (col m (m+1) p) := by
  rw [width]; lin only [nat_pos (R := R) m]

open Classical in
theorem base_left {x : Nat → G} {ν : G → R} {P : Co → R} {p : Nat} (hp : p < n) (h : P .x = nat (col m 0 p)) (g : G) :
    base n m x ν P g = ν g := by
  by_cases y : P .y = 1
  · have r : roomAt n m (P .x) = p := roomAt_eq hp ⟨le_of_eq h.symm, by rw [h]; exact le_of_lt col_ne⟩
    unfold base part
    rw [r, if_pos ⟨y, hp⟩, h, if_neg (lt_irrefl _), Grp.inv_one, Grp.mul_one]
    lin only []
  · exact base_low y g

open Classical in
theorem base_right {x : Nat → G} {ν : G → R} {P : Co → R} {p : Nat} (hp : p < n) (h : P .x = nat (col m (m+1) p)) (g : G) :
    base n m x ν P g = ν g := by
  by_cases y : P .y = 1
  · have r : roomAt n m (P .x) = p := roomAt_eq hp ⟨by rw [h]; exact le_of_lt col_ne, le_of_eq h⟩
    unfold base part
    rw [r, if_pos ⟨y, hp⟩, h, if_pos col_ne]
    have e : g * (x p)⁻¹ * x p = g := by grp
    have w : (nat (col m (m+1) p) - nat (col m 0 p)) * Fld.inv (nat (m+1)) = (1 : R) := by
      rw [width, ← inv_width (m := m)]; ring
    rw [e, w]
    lin only []
  · exact base_low y g

end Pieces

end OneBodyPrices

namespace OneBodyPrices
open OneBodyLoops

section Bound

variable {R : Type} [Fld R] {G : Type} [Grp G] {n m : Nat} {S : Nat → Nat → Bool}

open Classical in
/-- The roof of one room. Both positions lie in the same half of it. -/
theorem roof_step {x : Nat → G} {ν : G → R} {N : R} (hν : Slow n x ν) (hN : nat n ≤ N) {j p : Nat} (hj : j ≤ m) (hp : p < n)
    (hS : S j p = true) {P Q : Co → R}
    (hP : In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list P)
    (hQ : In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list Q)
    (half' : ∃ s, On s (lf 2 0 0 0 0 0 (-(nat (col m 0 p) + nat (col m (m+1) p)))) P ∧
      On s (lf 2 0 0 0 0 0 (-(nat (col m 0 p) + nat (col m (m+1) p)))) Q) (g : G) :
    gap (pot n m S x ν P g) (pot n m S x ν Q (g * rough n m S x P Q)) ≤
      gap (side n m P) (side n m Q) + gap (lift' m N P) (lift' m N Q) := by
  have z := zero_lt_one (R := R)
  have low : ∀ P : Co → R, In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list P →
      P .y = 1 ∧ nat (col m 0 p) ≤ P .x ∧ P .x ≤ nat (col m (m+1) p) := fun P h =>
    have h := in_box.mp h
    ⟨Num.le_antisymm' _ _ h.2.2.2.2.1 h.2.2.2.1, h.2.1, h.2.2.1⟩
  have at' : ∀ P : Co → R, In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list P → roomAt n m (P .x) = p :=
    fun P h => roomAt_eq hp (low P h).2
  have cut : ∀ (P : Co → R) (c : Nat → Prop), c p → nat (col m 0 p) ≤ P .x → P .x ≤ nat (col m (m+1) p) →
      pr x (fun q => c q ∧ nat (col m 0 q) < P .x) n = pr x c p * (if nat (col m 0 p) < P .x then x p else 1) := by
    intro P c hc a b
    have o (q : Nat) := room_order (m := m) (q := q) a b
    rw [pr_cut n hp fun q h _ u => (o q).2 h u.2]
    have e1 : pr x (fun q => c q ∧ nat (col m 0 q) < P .x) p = pr x c p :=
      pr_congr _ fun q h => ⟨fun u => u.1, fun u => ⟨u, (o q).1 h⟩⟩
    have e2 : (c p ∧ nat (col m 0 p) < P .x) = (nat (col m 0 p) < P .x) := propext ⟨fun u => u.2, fun u => ⟨hc, u⟩⟩
    rw [e1, e2]
  have all : ∀ P : Co → R, roofs n m x P = pr x (fun q => True ∧ nat (col m 0 q) < P .x) n := fun P =>
    pr_congr _ fun q _ => ⟨fun u => ⟨trivial, u⟩, fun u => u.2⟩
  have iw : 0 ≤ Fld.inv (nat (m+1) : R) := le_of_lt (inv_pos (nat_pos m))
  have t01 : ∀ P : Co → R, In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list P →
      0 ≤ part n m (P .x) ∧ part n m (P .x) ≤ 1 := by
    intro P h
    have l := low P h
    have w := width (R := R) (m := m) p
    unfold part
    rw [at' P h]
    refine ⟨mul_nonneg (by lin only [l.2.1]) iw, ?_⟩
    have k := mul_nonneg (show 0 ≤ nat (m+1) - (P .x - nat (col m 0 p)) by lin only [l.2.2, w]) iw
    lin only [k, inv_width (R := R) (m := m)]
  have val : ∀ (P : Co → R) (g : G), In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list P →
      base n m x ν P (g * pr x (fun q => S j q = true ∧ nat (col m 0 q) < P .x) n) =
        (1 - part n m (P .x)) * ν (g * pr x (fun q => S j q = true) p) +
          part n m (P .x) * ν (g * pr x (fun q => S j q = true) p * x p) := by
    intro P g h
    have l := low P h
    rw [cut P (fun q => S j q = true) hS l.2.1 l.2.2]
    unfold base
    rw [at' P h, if_pos ⟨l.1, hp⟩]
    generalize (if nat (col m 0 p) < P .x then x p else 1) = b
    have e : g * (pr x (fun q => S j q = true) p * b) * b⁻¹ = g * pr x (fun q => S j q = true) p := by grp
    rw [e]
  refine piece_step hN (A := In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list)
    (fun P => pr x (fun q => S j q = true ∧ nat (col m 0 q) < P .x) n)
    (fun P g => (1 - part n m (P .x)) * ν (g * pr x (fun q => S j q = true) p) +
          part n m (P .x) * ν (g * pr x (fun q => S j q = true) p * x p))
    (fun P Q hP hQ _ _ => ?_) (fun P Q hP hQ _ q => ?_) (fun P g h => val P g h) (fun P g h => ?_) hP hQ (fun g => ?_) g
  · have a := low P hP
    have b := low Q hQ
    have e1 := cut P (fun q => S j q = true) hS a.2.1 a.2.2
    have e2 := cut Q (fun q => S j q = true) hS b.2.1 b.2.2
    have e3 := cut P (fun _ => True) trivial a.2.1 a.2.2
    have e4 := cut Q (fun _ => True) trivial b.2.1 b.2.2
    show (pr x (fun q => S j q = true ∧ nat (col m 0 q) < P .x) n)⁻¹ *
      pr x (fun q => S j q = true ∧ nat (col m 0 q) < Q .x) n = _
    rw [if_pos ⟨a.1, b.1⟩, all P, all Q, e1, e2, e3, e4]
    grp
  · have a := low P hP
    rw [count_page' hj (in_box.mp hQ).1 q]
    refine pr_congr _ fun k _ => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_, .inl ⟨a.1, h.2⟩⟩⟩
    · rcases h.2.2 with ⟨_, u⟩ | ⟨u, _⟩
      · exact u
      · exact (u a.1).elim
    · intro u
      rw [a.1] at u
      exact (show False by lin only [u, bottom_low (R := R) m, z]).elim
  · have a := gap_ge (ν (g * pr x (fun q => S j q = true) p)) (ν g)
    have a' := slow_pr hν g (fun q => S j q = true) p (Nat.le_of_lt hp)
    have b := hν (g * pr x (fun q => S j q = true) p) p hp
    have t := t01 P h
    have pn := nat_lt (R := R) hp
    dsimp only
    generalize ν (g * pr x (fun q => S j q = true) p) = u at *
    generalize ν (g * pr x (fun q => S j q = true) p * x p) = u' at *
    generalize ν g = v at *
    generalize part n m (P .x) = s at *
    have w1 := mul_nonneg (sub_nonneg t.2) (show 0 ≤ nat n - (u - v) by lin only [a.1, a', pn, z])
    have w2 := mul_nonneg t.1 (show 0 ≤ nat n - (u' - v) by lin only [a.1, a', pn, b.1])
    have w3 := mul_nonneg (sub_nonneg t.2) (show 0 ≤ nat n + (u - v) by lin only [a.2, a', pn, z])
    have w4 := mul_nonneg t.1 (show 0 ≤ nat n + (u' - v) by lin only [a.2, a', pn, b.2])
    exact gap_le (by lin only [w1, w2]) (by lin only [w3, w4])
  · have b := hν (g * pr x (fun q => S j q = true) p) p hp
    have tP := t01 P hP
    have tQ := t01 Q hQ
    have lP := low P hP
    have lQ := low Q hQ
    have w := width (R := R) (m := m) p
    have sval : ∀ T : Co → R, In (box j (nat (col m 0 p)) (nat (col m (m+1) p)) 1 1 0 (half 1)).list T →
        side n m T = mn (part n m (T .x)) (1 - part n m (T .x)) := by
      intro T h
      have t := t01 T h
      unfold side tent
      rw [at' T h, if_pos hp, (low T h).1, mx_right (zero_le_one)]
      refine mn_left ?_
      rcases Num.le_total' (part n m (T .x)) (1 - part n m (T .x)) with k | k
      · rw [mn_left k]; exact t.2
      · rw [mn_right k]; lin only [t.1]
    have same : gap (part n m (P .x)) (part n m (Q .x)) ≤ gap (side n m P) (side n m Q) := by
      rw [sval P hP, sval Q hQ]
      have iv := inv_width (R := R) (m := m)
      obtain ⟨s, sP, sQ⟩ := half'
      have e (T : Co → R) : lf 2 0 0 0 0 0 (-(nat (col m 0 p) + nat (col m (m+1) p))) T = 2 * (T .x - nat (col m 0 p)) - nat (m+1) := by
        unfold lf; rw [w]; ring
      unfold On at sP sQ
      rw [e] at sP sQ
      cases s
      · have hP' : part n m (P .x) ≤ 1 - part n m (P .x) := by
          unfold part; rw [at' P hP]
          have k := mul_nonneg (show 0 ≤ nat (m+1) - 2 * (P .x - nat (col m 0 p)) by simp only [Bool.false_eq_true, if_false] at sP; lin only [sP]) iw
          lin only [k, iv]
        have hQ' : part n m (Q .x) ≤ 1 - part n m (Q .x) := by
          unfold part; rw [at' Q hQ]
          have k := mul_nonneg (show 0 ≤ nat (m+1) - 2 * (Q .x - nat (col m 0 p)) by simp only [Bool.false_eq_true, if_false] at sQ; lin only [sQ]) iw
          lin only [k, iv]
        rw [mn_left hP', mn_left hQ']; exact le_refl _
      · have hP' : 1 - part n m (P .x) ≤ part n m (P .x) := by
          unfold part; rw [at' P hP]
          have k := mul_nonneg (show 0 ≤ 2 * (P .x - nat (col m 0 p)) - nat (m+1) by simp only [if_true] at sP; exact sP) iw
          lin only [k, iv]
        have hQ' : 1 - part n m (Q .x) ≤ part n m (Q .x) := by
          unfold part; rw [at' Q hQ]
          have k := mul_nonneg (show 0 ≤ 2 * (Q .x - nat (col m 0 p)) - nat (m+1) by simp only [if_true] at sQ; exact sQ) iw
          lin only [k, iv]
        rw [mn_right hP', mn_right hQ']
        have k := gap_ge (1 - part n m (P .x)) (1 - part n m (Q .x))
        exact gap_le (by lin only [k.2]) (by lin only [k.1])
    refine Num.le_trans' _ _ _ ?_ same
    have k := gap_ge (part n m (P .x)) (part n m (Q .x))
    have k0 := gap_nonneg (part n m (P .x)) (part n m (Q .x))
    dsimp only
    generalize ν (g * pr x (fun q => S j q = true) p) = u at *
    generalize ν (g * pr x (fun q => S j q = true) p * x p) = u' at *
    generalize part n m (P .x) = s at *
    generalize part n m (Q .x) = s' at *
    generalize gap s s' = e at *
    have b1 : 0 ≤ 1 - (u' - u) := by lin only [b.1]
    have b2 : 0 ≤ 1 + (u' - u) := by lin only [b.2]
    have y1 := mul_nonneg (sub_nonneg k.1) b1
    have y2 := mul_nonneg (sub_nonneg k.2) b2
    have y3 := mul_nonneg (sub_nonneg k.1) b2
    have y4 := mul_nonneg (sub_nonneg k.2) b1
    exact gap_le (by lin only [y3, y4]) (by lin only [y1, y2])

end Bound

end OneBodyPrices

#print axioms OneBodyPrices.norm_slow
#print axioms OneBodyPrices.piece_step
#print axioms OneBodyPrices.roof_step

-- Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
import PbD

namespace PrintedBox

open UniversalBox
open GridMotion (Continuum Glide Walk Step solids cells)

/-! ### Putting the prints together

An order of assembly for the planned pieces also serves for the prints. Every step of one large cube
becomes `m` steps of one small cube. -/

section Assembly

open GridMotion (Line Legal Ride marks)

variable {P T : Type} {m : Int} {piece print : P → Cells}

/-- Places measured in small cubes. -/
def scale (m : Int) (a : P → Place) : P → Place := fun p =>
  ⟨m * (a p).x, m * (a p).y, m * (a p).z⟩

/-- On the way to a neighbouring place every small cube stays in the large cube of the start or in
the large cube of the end. -/
theorem cube_between (pos : 0 < m) {j x X d : Int} (low : 0 ≤ j) (high : j ≤ m)
    (unit : d = 1 ∨ d = -1) :
    (x - (m * X + j * d)) / m = x / m - X ∨ (x - (m * X + j * d)) / m = x / m - (X + d) := by
  have cube := cube_spec pos x
  have e₁ : m * (x / m - X) = m * (x / m) - m * X := Int.mul_sub ..
  rcases unit with rfl | rfl
  · have e₂ : m * (x / m - (X + 1)) = m * (x / m) - m * X - m := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_one]
      omega
    by_cases c : m * (x / m) + j ≤ x
    · exact .inl (cube_eq (by omega))
    · exact .inr (cube_eq (by omega))
  · have e₂ : m * (x / m - (X + -1)) = m * (x / m) - m * X + m := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_neg, Int.mul_one]
      omega
    by_cases c : x + j < m * (x / m) + m
    · exact .inl (cube_eq (by omega))
    · exact .inr (cube_eq (by omega))

theorem cube_still (pos : 0 < m) {x X : Int} : (x - m * X) / m = x / m - X := by
  have cube := cube_spec pos x
  have e : m * (x / m - X) = m * (x / m) - m * X := Int.mul_sub ..
  exact cube_eq (by omega)

/-- The same for a whole piece that moves one large cube in some direction. -/
theorem cell_between (pos : 0 < m) {j : Int} (low : 0 ≤ j) (high : j ≤ m) {b c : Place}
    (f : Face b c) {C : Cells} {x y z : Int}
    (h : C ((x - (m * b.x + j * (c.x - b.x))) / m) ((y - (m * b.y + j * (c.y - b.y))) / m)
      ((z - (m * b.z + j * (c.z - b.z))) / m)) :
    C (x / m - b.x) (y / m - b.y) (z / m - b.z) ∨ C (x / m - c.x) (y / m - c.y) (z / m - c.z) := by
  unfold Face at f
  have still : ∀ {u v w : Int}, v = w → (u - (m * v + j * (w - v))) / m = u / m - v := by
    intro u v w e
    rw [e, Int.sub_self, Int.mul_zero, Int.add_zero]
    exact cube_still pos
  have move : ∀ {u v w : Int}, w - v = 1 ∨ w - v = -1 →
      (u - (m * v + j * (w - v))) / m = u / m - v ∨
        (u - (m * v + j * (w - v))) / m = u / m - w := by
    intro u v w e
    have := cube_between (x := u) (X := v) pos low high e
    rwa [show v + (w - v) = w by omega] at this
  by_cases hx : b.x = c.x
  · rw [still hx] at h
    by_cases hy : b.y = c.y
    · rw [still hy] at h
      rcases move (u := z) (show c.z - b.z = 1 ∨ c.z - b.z = -1 by omega) with e | e <;> rw [e] at h
      · exact .inl h
      · exact .inr (by rwa [hx, hy] at h)
    · have hz : b.z = c.z := by omega
      rw [still hz] at h
      rcases move (u := y) (show c.y - b.y = 1 ∨ c.y - b.y = -1 by omega) with e | e <;> rw [e] at h
      · exact .inl h
      · exact .inr (by rwa [hx, hz] at h)
  · have hy : b.y = c.y := by omega
    have hz : b.z = c.z := by omega
    rw [still hy, still hz] at h
    rcases move (u := x) (show c.x - b.x = 1 ∨ c.x - b.x = -1 by omega) with e | e <;> rw [e] at h
    · exact .inl h
    · exact .inr (by rwa [hy, hz] at h)

open Classical in
/-- **The prints go together in the same order.** They take the same way in steps of one small cube,
one print at a time. -/
theorem steps_print (pos : 0 < m)
    (inside : ∀ p x y z, print p x y z → piece p (x / m) (y / m) (z / m)) {a b : P → Place}
    (s : Steps piece a b) : Steps print (scale m a) (scale m b) := by
  have still : ∀ {c : P → Place} {p : P} {x y z : Int},
      print p (x - (scale m c p).x) (y - (scale m c p).y) (z - (scale m c p).z) →
        piece p (x / m - (c p).x) (y / m - (c p).y) (z / m - (c p).z) := by
    intro c p x y z h
    have h := inside _ _ _ _ h
    simp only [scale, cube_still pos] at h
    exact h
  have whole : ∀ {c : P → Place}, UniversalBox.Clear piece c →
      UniversalBox.Clear print (scale m c) := fun ok p q ne x y z h h' =>
    ok p q ne _ _ _ (still h) (still h')
  induction s with
  | start ok => exact .start (whole ok)
  | @slide b c p s f same ok ih =>
    let w : Int → P → Place := fun j q => if q = p then
      ⟨m * (b p).x + j * ((c p).x - (b p).x), m * (b p).y + j * ((c p).y - (b p).y),
        m * (b p).z + j * ((c p).z - (b p).z)⟩ else scale m b q
    have at_p : ∀ j, w j p = ⟨m * (b p).x + j * ((c p).x - (b p).x),
        m * (b p).y + j * ((c p).y - (b p).y), m * (b p).z + j * ((c p).z - (b p).z)⟩ :=
      fun j => if_pos rfl
    have off_p : ∀ j q, q ≠ p → w j q = scale m b q := fun j q ne => if_neg ne
    have ok' := s.finish
    have meet : ∀ j, 0 ≤ j → j ≤ m → ∀ q, q ≠ p → ∀ x y z,
        print p (x - (w j p).x) (y - (w j p).y) (z - (w j p).z) →
        print q (x - (w j q).x) (y - (w j q).y) (z - (w j q).z) → False := by
      intro j low high q ne x y z h h'
      rw [at_p] at h
      rw [off_p j q ne] at h'
      have h' := still h'
      rcases cell_between pos low high f (inside _ _ _ _ h) with h | h
      · exact ok' p q (Ne.symm ne) _ _ _ h h'
      · rw [← same q ne] at h'
        exact ok p q (Ne.symm ne) _ _ _ h h'
    have clear : ∀ j, 0 ≤ j → j ≤ m → UniversalBox.Clear print (w j) := by
      intro j low high q q' ne x y z h h'
      by_cases e : q = p
      · subst e
        exact meet j low high q' (Ne.symm ne) x y z h h'
      · by_cases e' : q' = p
        · subst e'
          exact meet j low high q e x y z h' h
        · rw [off_p j _ e] at h
          rw [off_p j _ e'] at h'
          exact ok' q q' ne _ _ _ (still h) (still h')
    have go : ∀ k : Nat, (k : Int) ≤ m → Steps print (scale m a) (w k) := by
      intro k
      induction k with
      | zero =>
        intro _
        have e : w ((0 : Nat) : Int) = scale m b := by
          funext q
          by_cases h : q = p
          · subst h
            rw [at_p]
            simp [scale]
          · exact off_p _ q h
        rwa [e]
      | succ k ihk =>
        intro high
        refine .slide p (ihk (by omega)) ?_ (fun q ne => by rw [off_p _ q ne, off_p _ q ne])
          (clear _ (by omega) high)
        rw [at_p, at_p]
        unfold Face at f ⊢
        have e : ∀ d : Int, (((k + 1 : Nat) : Int)) * d = k * d + d := fun d => by
          rw [Int.ofNat_add, Int.add_mul]
          show (k : Int) * d + 1 * d = _
          rw [Int.one_mul]
        simp only [e]
        omega
    obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    have last : w (k : Int) = scale m c := by
      funext q
      by_cases h : q = p
      · subst h
        rw [at_p, ← e]
        simp only [scale, Int.mul_sub]
        congr 1 <;> omega
      · rw [off_p _ q h]
        simp only [scale, same q h]
    rw [← last]
    exact go k (by omega)

/-- Prints of pieces that lie far apart lie far apart. -/
theorem spread_print (pos : 0 < m)
    (inside : ∀ p x y z, print p x y z → piece p (x / m) (y / m) (z / m)) {gap : Nat}
    {far : P → Place} (s : Spread piece gap far) : Spread print gap (scale m far) := by
  intro p q ne x y z u v w hp hq
  have cz := cube_spec pos z
  have cw := cube_spec pos w
  have wide : (gap : Int) ≤ m * gap := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ m) (by omega : (0 : Int) ≤ gap)
    rwa [Int.one_mul] at this
  have grow : ∀ {i j k l : Int}, i + j + gap < k + l → m * i + m * j + m * gap + m ≤ m * k + m * l := by
    intro i j k l h
    have := Int.mul_le_mul_of_nonneg_left (by omega : i + j + gap + 1 ≤ k + l) (by omega : 0 ≤ m)
    simpa only [Int.mul_add, Int.mul_one] using this
  rcases s p q ne _ _ _ _ _ _ (inside _ _ _ _ hp) (inside _ _ _ _ hq) with h | h
  · have := grow h
    exact .inl (by show z + m * (far p).z + gap < w + m * (far q).z; omega)
  · have := grow h
    exact .inr (by show w + m * (far q).z + gap < z + m * (far p).z; omega)

#print axioms steps_print
#print axioms spread_print

end Assembly

end PrintedBox

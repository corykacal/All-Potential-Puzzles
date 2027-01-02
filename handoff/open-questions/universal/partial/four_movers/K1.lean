-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
-- PARTIAL, a fragment to be placed inside FourMovers.lean. See the README.md of this handoff folder.

section Steps
variable {K : Complex} {d : Design R}

def blend (t t' : Vec R) (r : R) : Vec R :=
  ⟨(1 - r) * t.x + r * t'.x, (1 - r) * t.y + r * t'.y, (1 - r) * t.z + r * t'.z⟩

theorem line_pose (t t' : Vec R) (a b c : Face) (r : R) :
    line (pose d t a b c) (pose d t' a b c) r = pose d (blend t t' r) a b c := by
  unfold line pose blend
  congr 1 <;> ext <;> simp only [mul_x, mul_y, mul_z] <;> ring

theorem line_zero (p q : Pose R) : line p q 0 = p := by
  unfold line
  ext <;> simp only <;> ring

theorem line_one (p q : Pose R) : line p q 1 = q := by
  unfold line
  ext <;> simp only <;> ring

theorem pose_congr {t : Vec R} {a b c a' b' c' : Face} (hx : 0 ≤ t.x) (hy : 0 ≤ t.y) (hz : 0 ≤ t.z)
    (ea : 0 < t.x → a = a') (eb : 0 < t.y → b = b') (ec : 0 < t.z → c = c') :
    pose d t a b c = pose d t a' b' c' := by
  have same : ∀ (s : R) (f g : Face), 0 ≤ s → (0 < s → f = g) → s * d.u f = s * d.u g := by
    intro s f g h0 h
    rcases eq_or_pos h0 with k | k
    · rw [k]
      ext <;> simp only [mul_x, mul_y, mul_z] <;> ring
    · rw [h k]
  unfold pose
  rw [same _ _ _ hx ea, same _ _ _ hy eb, same _ _ _ hz ec]

/-- A selector pose with equal faces shows its own point if the faces are nested. -/
theorem nested_reads {t : Vec R} {a b c : Face} {k : R} (k0 : 0 < k)
    (hx : 0 ≤ t.x) (hy : 0 ≤ t.y) (hz : 0 ≤ t.z) (lab : Labels K t a b c) (hk : Simplex (k * t))
    (e : pose d t a b c = place d ⟨k * t, a, b, c⟩) (n : Nested t a b c) :
    Reads K d (pose d t a b c) ⟨k * t, a, b, c⟩ := by
  have up : ∀ {s : R}, 0 ≤ s → (0 < k * s → 0 < s) := by
    intro s h g
    refine pos_of_ne h fun z => ?_
    rw [z, mul_zero] at g
    exact lt_irrefl _ g
  exact ⟨⟨hk, ⟨fun h => lab.1 (up hx h), fun h => lab.2.1 (up hy h), fun h => lab.2.2 (up hz h)⟩,
    ⟨fun h g => n.1 (up hx h) (up hy g), fun h g => n.2.1 (up hx h) (up hz g),
      fun h g => n.2.2 (up hy h) (up hz g)⟩⟩, .inl e⟩

/-- **A straight piece of a play stays in one simplex or on one arm.** In both cases the two
points that its ends show lie in one simplex. They are equal if the piece is on an arm. -/
theorem step_cell (F : Fits K d) {p q : Pose R} (h : Straight K d p q) {q0 q1 : Pt R}
    (r0 : Reads K d p q0) (r1 : Reads K d q q1) : (∃ a b c, Close K q0 q1 a b c) ∧
      (Same q0 q1 ∨ p = place d q0 ∧ q = place d q1) := by
  have o := one_pos (R := R)
  have he := half_eq (R := R)
  have h0 := rec_pos (two_pos (R := R))
  have h0 : (0 : R) < half := h0
  have h1 : (half : R) < 1 := by lin
  have hp : Passes K d p := line_zero p q ▸ h 0 (le_refl _) (le_of_lt o)
  have hq : Passes K d q := line_one p q ▸ h 1 (le_of_lt o) (le_refl _)
  have hm := h half (le_of_lt h0) (le_of_lt h1)
  obtain ⟨t, a, b, c, rfl, tx, ty, tz, lab, k, k0, hk, e⟩ := passes_strokes F hp
  obtain ⟨t', a', b', c', rfl, tx', ty', tz', lab', k', k0', hk', e'⟩ := passes_strokes F hq
  obtain ⟨m, A, B, C, em, mx, my, mz, labm, -⟩ := passes_strokes F hm
  have cC := congrArg Pose.C em
  have c1 := congrArg Pose.U1 em
  have c2 := congrArg Pose.U2 em
  have c3 := congrArg Pose.U3 em
  simp only [line, pose] at cC c1 c2 c3
  have dbl : ∀ {x y z : R}, (1 - half) * x + half * y = z → 2 * z = x + y := by
    intro x y z h
    rw [← h]
    lin [mulEQ he x, mulEQ he y]
  have sx := dbl (congrArg Vec.x cC)
  have sy := dbl (congrArg Vec.y cC)
  have sz := dbl (congrArg Vec.z cC)
  have fA := same_face F tx tx' mx lab.1 lab'.1 labm.1 sx (dbl (congrArg Vec.x c1))
    (dbl (congrArg Vec.y c1)) (dbl (congrArg Vec.z c1))
  have fB := same_face F ty ty' my lab.2.1 lab'.2.1 labm.2.1 sy (dbl (congrArg Vec.x c2))
    (dbl (congrArg Vec.y c2)) (dbl (congrArg Vec.z c2))
  have fC := same_face F tz tz' mz lab.2.2 lab'.2.2 labm.2.2 sz (dbl (congrArg Vec.x c3))
    (dbl (congrArg Vec.y c3)) (dbl (congrArg Vec.z c3))
  clear em cC c1 c2 c3 hm
  -- use the faces of the middle for both ends
  have Lp : Labels K t A B C := ⟨fun h => fA.1 h ▸ lab.1 h, fun h => fB.1 h ▸ lab.2.1 h,
    fun h => fC.1 h ▸ lab.2.2 h⟩
  have Lq : Labels K t' A B C := ⟨fun h => fA.2 h ▸ lab'.1 h, fun h => fB.2 h ▸ lab'.2.1 h,
    fun h => fC.2 h ▸ lab'.2.2 h⟩
  have pp := pose_congr (d := d) tx ty tz fA.1 fB.1 fC.1
  have pq := pose_congr (d := d) tx' ty' tz' fA.2 fB.2 fC.2
  have up : ∀ {k s : R}, 0 < k → 0 ≤ s → (0 < k * s → 0 < s) := by
    intro k s k0 h g
    refine pos_of_ne h fun z => ?_
    rw [z, mul_zero] at g
    exact lt_irrefl _ g
  have e : pose d t A B C = place d ⟨k * t, A, B, C⟩ := by
    rw [← pp, e]
    exact place_same hk ⟨rfl, fun h => fA.1 (up k0 tx h), fun h => fB.1 (up k0 ty h),
      fun h => fC.1 (up k0 tz h)⟩
  have e' : pose d t' A B C = place d ⟨k' * t', A, B, C⟩ := by
    rw [← pq, e']
    exact place_same hk' ⟨rfl, fun h => fA.2 (up k0' tx' h), fun h => fB.2 (up k0' ty' h),
      fun h => fC.2 (up k0' tz' h)⟩
  rw [pp] at r0 hp h
  rw [pq] at r1 hq h
  have mid : ∀ r : R, 0 < r → r < 1 → 0 ≤ (blend t t' r).x ∧ 0 ≤ (blend t t' r).y ∧ 0 ≤ (blend t t' r).z ∧
      (0 < t.x ∨ 0 < t'.x → 0 < (blend t t' r).x) ∧ (0 < t.y ∨ 0 < t'.y → 0 < (blend t t' r).y) ∧
      (0 < t.z ∨ 0 < t'.z → 0 < (blend t t' r).z) ∧ Labels K (blend t t' r) A B C ∧
      Passes K d (pose d (blend t t' r) A B C) := by
    intro r r0 r1
    have r1' := pos_sub r1
    have nn : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → 0 ≤ (1 - r) * x + r * y := by
      intro x y hx hy
      have := mul_nonneg (le_of_lt r1') hx
      have := mul_nonneg (le_of_lt r0) hy
      lin
    have pp : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → (0 < x ∨ 0 < y) → 0 < (1 - r) * x + r * y := by
      intro x y hx hy h
      have a := mul_nonneg (le_of_lt r1') hx
      have b := mul_nonneg (le_of_lt r0) hy
      rcases h with h | h
      · have := mul_pos r1' h; lin
      · have := mul_pos r0 h; lin
    have back : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → 0 < (1 - r) * x + r * y → 0 < x ∨ 0 < y := by
      intro x y hx hy h
      rcases eq_or_pos hx with z | z
      · rcases eq_or_pos hy with w | w
        · rw [z, w] at h
          exact absurd (by ring) (ne_of_pos h)
        · exact .inr w
      · exact .inl z
    refine ⟨nn tx tx', nn ty ty', nn tz tz', pp tx tx', pp ty ty', pp tz tz',
      ⟨fun h => (back tx tx' h).elim Lp.1 Lq.1, fun h => (back ty ty' h).elim Lp.2.1 Lq.2.1,
        fun h => (back tz tz' h).elim Lp.2.2 Lq.2.2⟩, ?_⟩
    rw [← line_pose]
    exact h r (le_of_lt r0) (le_of_lt r1)
  have inner : ∀ r : R, 0 < r → r < 1 → OK K d .p12 A B (blend t t' r).x (blend t t' r).y 1 ∧
      OK K d .p13 A C (blend t t' r).x (blend t t' r).z 1 ∧
      OK K d .p23 B C (blend t t' r).y (blend t t' r).z 1 := by
    intro r r0 r1
    obtain ⟨n1, n2, n3, -, -, -, L, P⟩ := mid r r0 r1
    exact (passes_pose F n1 n2 n3 P.mass.2.2.2 L).mp P
  -- a wrong pair that is used all the way keeps its shares
  have keep : ∀ (p : Pair) (f g : Face) (x y x' y' : R), 0 ≤ x → 0 ≤ y → 0 ≤ x' → 0 ≤ y' → ¬ f ⊆ g →
      (∀ r, 0 < r → r < 1 → 0 < (1 - r) * x + r * x') → (∀ r, 0 < r → r < 1 → 0 < (1 - r) * y + r * y') →
      (∀ r, 0 < r → r < 1 → OK K d p f g ((1 - r) * x + r * x') ((1 - r) * y + r * y') 1) →
      (0 < x ↔ 0 < y) ∧ (0 < x' ↔ 0 < y') := by
    intro p f g x y x' y' x0 y0 x0' y0' bad px py ok
    obtain ⟨L, hL⟩ := clash_list F.gen p
    obtain ⟨z, hz, z1, z2⟩ := linear_zero (L.map fun ρ => ((1 - ρ.s) * x - ρ.s * y,
      ((1 - ρ.s) * x' - ρ.s * y') - ((1 - ρ.s) * x - ρ.s * y))) (by
      intro r r0 r1
      rcases ok r r0 r1 with z | z | z | ⟨ρ, cl, _, _, e, _⟩
      · exact absurd z (ne_of_pos (px r r0 r1))
      · exact absurd z (ne_of_pos (py r r0 r1))
      · exact absurd z bad
      · refine ⟨_, List.mem_map.mpr ⟨ρ, (hL ρ).mpr cl, rfl⟩, ?_⟩
        show (1 - ρ.s) * x - ρ.s * y + r * (((1 - ρ.s) * x' - ρ.s * y') - ((1 - ρ.s) * x - ρ.s * y)) = 0
        lin)
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hz
    have cl := (hL ρ).mp hρ
    have s0 := cl.s0
    have s1 := pos_sub cl.s1
    simp only at z1 z2
    have iff : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → (1 - ρ.s) * x = ρ.s * y → (0 < x ↔ 0 < y) := by
      intro x y hx hy e
      constructor
      · intro h
        refine pos_of_ne hy fun z => ?_
        rw [z, mul_zero] at e
        exact ne_mul (ne_of_pos s1) (ne_of_pos h) e
      · intro h
        refine pos_of_ne hx fun z => ?_
        rw [z, mul_zero] at e
        exact ne_mul (ne_of_pos s0) (ne_of_pos h) e.symm
    exact ⟨iff x0 y0 (by lin), iff x0' y0' (by lin)⟩
  have aP := arm_reads F hp tx ty tz Lp k0 hk e
  have aQ := arm_reads F hq tx' ty' tz' Lq k0' hk' e'
  have meet : ∀ {f : Face}, Reads K d (pose d t A B C) (corner f) →
      Reads K d (pose d t' A B C) (corner f) → (∃ a b c, Close K q0 q1 a b c) ∧
      (Same q0 q1 ∨ pose d t A B C = place d q0 ∧ pose d t' A B C = place d q1) := fun h h' =>
    have s := (reads_unique F r0 h).trans (reads_unique F h' r1)
    ⟨⟨_, _, _, close_same r0.1 s⟩, .inl s⟩
  rcases Classical.em ((0 < t.x ∨ 0 < t'.x) → (0 < t.y ∨ 0 < t'.y) → A ⊆ B) with g12 | g12
  · rcases Classical.em ((0 < t.y ∨ 0 < t'.y) → (0 < t.z ∨ 0 < t'.z) → B ⊆ C) with g23 | g23
    · rcases Classical.em ((0 < t.x ∨ 0 < t'.x) → (0 < t.z ∨ 0 < t'.z) → A ⊆ C) with g13 | g13
      · -- all faces are nested
        have S0 := reads_unique F r0 (nested_reads k0 tx ty tz Lp hk e
          ⟨fun h g => g12 (.inl h) (.inl g), fun h g => g13 (.inl h) (.inl g), fun h g => g23 (.inl h) (.inl g)⟩)
        have S1 := reads_unique F r1 (nested_reads k0' tx' ty' tz' Lq hk' e'
          ⟨fun h g => g12 (.inr h) (.inr g), fun h g => g13 (.inr h) (.inr g), fun h g => g23 (.inr h) (.inr g)⟩)
        refine ⟨?_, .inr ⟨e.trans (place_same r0.1.1 S0).symm, e'.trans (place_same r1.1.1 S1).symm⟩⟩
        refine ⟨A, B, C, S0.2.1, S1.2.1, S0.2.2.1, S1.2.2.1, S0.2.2.2, S1.2.2.2, ?_, ?_, ?_⟩ <;>
          rw [S0.1, S1.1]
        · exact fun h g => g12 (h.imp (up k0 tx) (up k0' tx')) (g.imp (up k0 ty) (up k0' ty'))
        · exact fun h g => g13 (h.imp (up k0 tx) (up k0' tx')) (g.imp (up k0 tz) (up k0' tz'))
        · exact fun h g => g23 (h.imp (up k0 ty) (up k0' ty')) (g.imp (up k0 tz) (up k0' tz'))
      · -- only vertex and triangle are wrong: this cannot pass
        exfalso
        have x0 : 0 < t.x ∨ 0 < t'.x := Classical.byContradiction fun k => g13 fun h => absurd h k
        have z0 : 0 < t.z ∨ 0 < t'.z := Classical.byContradiction fun k => g13 fun _ h => absurd h k
        have AC : ¬ A ⊆ C := fun k => g13 fun _ _ => k
        have ny : ¬ (0 < t.y ∨ 0 < t'.y) := fun y0 => AC fun _ h => g23 y0 z0 (g12 x0 y0 h)
        have y1 : t.y = 0 := (eq_or_pos ty).resolve_right fun h => ny (.inl h)
        have y2 : t'.y = 0 := (eq_or_pos ty').resolve_right fun h => ny (.inr h)
        obtain ⟨n1, n2, n3, p1, -, p3, L, P⟩ := mid half h0 h1
        have p1 := p1 x0
        have p3 := p3 z0
        have yz : (blend t t' half).y = 0 := by
          show (1 - half) * t.y + half * t'.y = 0
          rw [y1, y2]; ring
        rcases (solution_set F _).mp P with ⟨q, qc, eq⟩ | ⟨S, ok, x, s0, s1, eq⟩
        · obtain ⟨m', a1, b1, c1, e1, w1, w2, w3, l1, κ, κ0, hκ, e2⟩ := passes_strokes F P
          have hc : blend t t' half = m' := congrArg Pose.C e1
          subst hc
          have sm : Same (⟨κ * blend t t' half, A, B, C⟩ : Pt R) q := by
            have lb : Labels K (κ * blend t t' half) A B C :=
              ⟨fun h => L.1 (up κ0 n1 h), fun h => L.2.1 (up κ0 n2 h), fun h => L.2.2 (up κ0 n3 h)⟩
            refine place_inj F hκ lb qc.1 qc.2.1 ?_
            rw [← eq]
            have : d.height (κ * blend t t' half) = κ := by
              have one : d.height (blend t t' half) = 1 := P.mass.2.2.2
              rw [height_scale d (le_of_lt κ0), one, mul_one]
            unfold place
            rw [this]
            have r := mul_rec (ne_of_pos κ0)
            congr 1
            ext <;> simp only [mul_x, mul_y, mul_z]
            · lin [mulEQ r (blend t t' half).x]
            · lin [mulEQ r (blend t t' half).y]
            · lin [mulEQ r (blend t t' half).z]
          have X : 0 < κ * (blend t t' half).x := mul_pos κ0 p1
          have Z : 0 < κ * (blend t t' half).z := mul_pos κ0 p3
          have n := qc.2.2.2.1 (sm.1 ▸ X) (sm.1 ▸ Z)
          rw [← sm.2.1 X, ← sm.2.2.2 Z] at n
          exact AC n
        · have hc := congrArg Pose.C eq
          simp only [pose, place] at hc
          have hy := congrArg Vec.y hc
          have hx := congrArg Vec.x hc
          have hz := congrArg Vec.z hc
          simp only [mul_x, mul_y, mul_z] at hx hy hz
          have sl := (spur_len F ok).2
          have H0 := rec_pos (height_pos F (spur_simplex ok s0 (by lin)).1)
          generalize rec' (d.height (S.point x).m) = κ at *
          rw [yz] at hy
          rw [hx] at p1
          rw [hz] at p3
          have sy : (S.point x).m.y = 0 := (mul_eq_zero hy.symm).resolve_left (ne_of_pos H0)
          rcases eq_or_pos s0 with w | w
          · rw [w] at p1 p3
            cases S with
            | top ρ f =>
              have : κ * (ρ.s * 0) = 0 := by ring
              exact lt_irrefl _ (this ▸ (show 0 < κ * (ρ.s * 0) from p1))
            | foot ρ f =>
              have : κ * ((1 - ρ.s) * 0) = 0 := by ring
              exact lt_irrefl _ (this ▸ (show 0 < κ * ((1 - ρ.s) * 0) from p3))
          · exact ne_of_pos (spur_inner F ok w s1).2.1 sy
    · have y0 : 0 < t.y ∨ 0 < t'.y := Classical.byContradiction fun k => g23 fun h => absurd h k
      have z0 : 0 < t.z ∨ 0 < t'.z := Classical.byContradiction fun k => g23 fun _ h => absurd h k
      have BC : ¬ B ⊆ C := fun k => g23 fun _ _ => k
      have ks := keep .p23 B C t.y t.z t'.y t'.z ty tz ty' tz' BC
        (fun r a b => (mid r a b).2.2.2.2.1 y0) (fun r a b => (mid r a b).2.2.2.2.2.1 z0)
        (fun r a b => (inner r a b).2.2)
      exact meet (aP.2 BC ks.1).2 (aQ.2 BC ks.2).2
  · have x0 : 0 < t.x ∨ 0 < t'.x := Classical.byContradiction fun k => g12 fun h => absurd h k
    have y0 : 0 < t.y ∨ 0 < t'.y := Classical.byContradiction fun k => g12 fun _ h => absurd h k
    have AB : ¬ A ⊆ B := fun k => g12 fun _ _ => k
    have ks := keep .p12 A B t.x t.y t'.x t'.y tx ty tx' ty' AB
      (fun r a b => (mid r a b).2.2.2.1 x0) (fun r a b => (mid r a b).2.2.2.2.1 y0)
      (fun r a b => (inner r a b).1)
    exact meet (aP.1 AB ks.1).2 (aQ.1 AB ks.2).2

theorem step_close (F : Fits K d) {p q : Pose R} (h : Straight K d p q) {q0 q1 : Pt R}
    (r0 : Reads K d p q0) (r1 : Reads K d q q1) : ∃ a b c, Close K q0 q1 a b c :=
  (step_cell F h r0 r1).1

end Steps

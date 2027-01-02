-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ## What one pair test allows -/

theorem lo_ne_hi (p : Pair) : p.lo ≠ p.hi := by cases p <;> decide

theorem kind_ne {K : Complex} {i j : Nat} {a b : Face} (h : Kind K i a) (g : Kind K j b)
    (e : i ≠ j) : a ≠ b := fun k => e (by rw [← h.2, ← g.2, k])

/-- A pair test holds for the strokes `x` and `y` of the faces `v` and `w` up to the height `H`:
a stroke is zero, the faces are nested, or the wrong pair looks like a right pair with room. -/
def OK (K : Complex) (d : Design R) (p : Pair) (v w : Face) (x y H : R) : Prop :=
  x = 0 ∨ y = 0 ∨ v ⊆ w ∨ ∃ ρ, Clash K d.u p ρ ∧ ρ.v = v ∧ ρ.w = w ∧ (1 - ρ.s) * x = ρ.s * y ∧
    d.e p * ρ.m * (x + y) ≤ H

theorem pair_iff {K : Complex} {d : Design R} (F : Fits K d) (p : Pair) (v w : Face) {x y : R}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (kv : 0 < x → Kind K p.lo v) (kw : 0 < y → Kind K p.hi w)
    (hs : x + y + d.l p * bump d.n (d.cut p) x y ≤ 1) :
    Diff K d p (x * d.u v - y * d.u w) ↔ OK K d p v w x y 1 := by
  have hb := mul_nonneg (F.l0 p) (bump_nonneg d.n x y (d.cut p))
  constructor
  · intro h
    unfold OK
    rcases eq_or_pos hx with x0 | x0
    · exact .inl x0
    rcases eq_or_pos hy with y0 | y0
    · exact .inr (.inl y0)
    rcases Classical.em (v ⊆ w) with vw | vw
    · exact .inr (.inr (.inl vw))
    have kv := kv x0
    have kw := kw y0
    have nvw := kind_ne kv kw (lo_ne_hi p)
    rcases h with e | ⟨a, ka, z, _, _, e⟩ | ⟨b, kb, z, _, _, e⟩ |
      ⟨a, b, ka, kb, ab, x', y', st, e⟩
    · have k := F.gen.ind2 v kv.1 w kw.1 nvw x y (by
        have ex := congrArg Vec.x e
        have ey := congrArg Vec.y e
        have ez := congrArg Vec.z e
        simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] at ex ey ez
        ext <;> simp only [mul_x, mul_y, mul_z] <;> lin)
      exact absurd k.1 (ne_of_pos x0)
    · have ex := congrArg Vec.x e
      have ey := congrArg Vec.y e
      have ez := congrArg Vec.z e
      simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] at ex ey ez
      rcases Classical.em (a = v) with av | av
      · subst av
        have k := F.gen.ind2 a kv.1 w kw.1 nvw (x - z) y (by
          ext <;> simp only [mul_x, mul_y, mul_z] <;> lin)
        exact absurd k.2 (ne_of_pos y0)
      · have k := det_zero (a := x) (b := -y) (c := -z)
          (F.gen.ind3 v kv.1 w kw.1 a ka.1 nvw (Ne.symm av)
            (kind_ne kw ka (Ne.symm (lo_ne_hi p)))) (by lin) (by lin) (by lin)
        exact absurd k.1 (ne_of_pos x0)
    · have ex := congrArg Vec.x e
      have ey := congrArg Vec.y e
      have ez := congrArg Vec.z e
      simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] at ex ey ez
      rcases Classical.em (b = w) with bw | bw
      · subst bw
        have k := F.gen.ind2 v kv.1 b kw.1 nvw x (y - z) (by
          ext <;> simp only [mul_x, mul_y, mul_z] <;> lin)
        exact absurd k.1 (ne_of_pos x0)
      · have k := det_zero (a := x) (b := -y) (c := z)
          (F.gen.ind3 v kv.1 w kw.1 b kb.1 nvw (kind_ne kv kb (lo_ne_hi p)) (Ne.symm bw))
          (by lin) (by lin) (by lin)
        exact absurd k.1 (ne_of_pos x0)
    · have ex := congrArg Vec.x e
      have ey := congrArg Vec.y e
      have ez := congrArg Vec.z e
      simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] at ex ey ez
      obtain ⟨x0', y0', st⟩ := (stroke_iff d p (F.l0 p) x' y').mp st
      rcases Classical.em (a = v) with av | av
      · subst av
        rcases Classical.em (b = w) with bw | bw
        · exact absurd (bw ▸ ab) vw
        · have k := det_zero (a := x - x') (b := -y) (c := y')
            (F.gen.ind3 a kv.1 w kw.1 b kb.1 nvw (kind_ne kv kb (lo_ne_hi p)) (Ne.symm bw))
            (by lin) (by lin) (by lin)
          have := k.2.1
          exact absurd (show y = 0 by lin) (ne_of_pos y0)
      rcases Classical.em (b = w) with bw | bw
      · subst bw
        have k := det_zero (a := x) (b := y' - y) (c := -x')
            (F.gen.ind3 v kv.1 b kw.1 a ka.1 nvw (Ne.symm av)
              (kind_ne kw ka (Ne.symm (lo_ne_hi p)))) (by lin) (by lin) (by lin)
        exact absurd k.1 (ne_of_pos x0)
      have x1 : 0 < x' := pos_of_ne x0' fun z => by
        rw [z] at ex ey ez
        have k := det_zero (a := x) (b := -y) (c := y')
          (F.gen.ind3 v kv.1 w kw.1 b kb.1 nvw (kind_ne kv kb (lo_ne_hi p)) (Ne.symm bw))
          (by lin) (by lin) (by lin)
        exact ne_of_pos x0 k.1
      have y1 : 0 < y' := pos_of_ne y0' fun z => by
        rw [z] at ex ey ez
        have k := det_zero (a := x) (b := -y) (c := -x')
          (F.gen.ind3 v kv.1 w kw.1 a ka.1 nvw (Ne.symm av)
            (kind_ne kw ka (Ne.symm (lo_ne_hi p)))) (by lin) (by lin) (by lin)
        exact ne_of_pos x0 k.1
      have S0 : 0 < x + y := by lin
      have S1 : 0 < x' + y' := by lin
      have c0 := rec_pos S0
      have c1 := rec_pos S1
      have ce := mul_rec (ne_of_pos S0)
      have ce' := mul_rec (ne_of_pos S1)
      generalize hc : rec' (x + y) = c at *
      generalize hc' : rec' (x' + y') = c' at *
      have i1 : 1 - c * x = c * y := by lin
      have i2 : c * (x' + y') * (c' * x') = c * x' := by lin [mulEQ ce' (c * x')]
      have i3 : 1 - c' * x' = c' * y' := by lin
      have i4 : c * (x' + y') * (c' * y') = c * y' := by lin [mulEQ ce' (c * y')]
      have cl : Clash K d.u p ⟨v, w, a, b, c * x, c' * x', c * (x' + y')⟩ := by
        refine ⟨kv, kw, ka, kb, vw, ab, mul_pos c0 x0, ?_, mul_pos c1 x1, ?_, mul_pos c0 S1, ?_⟩
        · show c * x < 1
          lin [mul_pos c0 y0]
        · show c' * x' < 1
          lin [mul_pos c1 y1]
        · show (c * x) * d.u v - (1 - c * x) * d.u w =
            (c * (x' + y') * (c' * x')) * d.u a - (c * (x' + y') * (1 - c' * x')) * d.u b
          rw [i1, i3, i2, i4]
          ext <;> simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z]
          · lin [mulEQ ex c]
          · lin [mulEQ ey c]
          · lin [mulEQ ez c]
      refine .inr (.inr (.inr ⟨_, cl, rfl, rfl, ?_, ?_⟩))
      · show (1 - c * x) * x = c * x * y
        rw [i1]; ring
      · show d.e p * (c * (x' + y')) * (x + y) ≤ 1
        have b := bump_at (n := d.n) (x := x') (y := y') (r := c' * x') (rs := d.cut p)
          (mul_nonneg (le_of_lt F.n0) (le_of_lt S1)) (by rw [i3]; ring) ((F.cut p _).mpr ⟨_, cl, rfl⟩)
        rw [b] at st
        unfold Design.e
        lin [mulEQ ce ((1 + d.l p * d.n) * (x' + y'))]
  · intro h
    unfold OK at h
    have x1 : x ≤ 1 := by lin
    have y1 : y ≤ 1 := by lin
    rcases eq_or_pos hx with x0 | x0
    · rcases eq_or_pos hy with y0 | y0
      · left
        rw [x0, y0]
        ext <;> simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] <;> ring
      · right; right; left
        refine ⟨w, kw y0, y, hy, y1, ?_⟩
        rw [x0]
        ext <;> simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] <;> ring
    rcases eq_or_pos hy with y0 | y0
    · right; left
      refine ⟨v, kv x0, x, hx, x1, ?_⟩
      rw [y0]
      ext <;> simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] <;> ring
    rcases h with z | z | vw | ⟨ρ, cl, rfl, rfl, e, m⟩
    · exact absurd z (ne_of_pos x0)
    · exact absurd z (ne_of_pos y0)
    · right; right; right
      exact ⟨v, w, kv x0, kw y0, vw, x, y, (stroke_iff d p (F.l0 p) x y).mpr ⟨hx, hy, hs⟩, rfl⟩
    · right; right; right
      have S0 : 0 < x + y := by lin
      have r1 : 0 < 1 - ρ.r := pos_sub cl.r1
      have q0 := mul_pos S0 cl.m0
      refine ⟨ρ.a, ρ.b, cl.ka, cl.kb, cl.good, (x + y) * ρ.m * ρ.r, (x + y) * ρ.m * (1 - ρ.r),
        (stroke_iff d p (F.l0 p) _ _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · exact le_of_lt (mul_pos q0 cl.r0)
      · exact le_of_lt (mul_pos q0 r1)
      · have su : (x + y) * ρ.m * ρ.r + (x + y) * ρ.m * (1 - ρ.r) = (x + y) * ρ.m := by ring
        rw [bump_at (r := ρ.r) _ (by ring) ((F.cut p _).mpr ⟨_, cl, rfl⟩), su]
        · unfold Design.e at m
          lin
        · rw [su]; exact mul_nonneg (le_of_lt F.n0) (le_of_lt q0)
      · have ex := congrArg Vec.x cl.eq
        have ey := congrArg Vec.y cl.eq
        have ez := congrArg Vec.z cl.eq
        simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] at ex ey ez
        have xs : x = (x + y) * ρ.s := by lin
        have ys : y = (x + y) * (1 - ρ.s) := by lin
        generalize x + y = S at *
        subst xs ys
        ext <;> simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z]
        · lin [mulEQ ex S]
        · lin [mulEQ ey S]
        · lin [mulEQ ez S]

-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import FMa
namespace FourMovers
open FourSelectors
variable {R : Type} [Num R]

/-! ## The exact solution set -/

section Solutions
variable {K : Complex} {d : Design R}

theorem ok_scale {p : Pair} {v w : Face} {x y H k : R} (k0 : 0 < k) (hk : H * k = 1) :
    OK K d p v w (k * x) (k * y) 1 ↔ OK K d p v w x y H := by
  have z : ∀ {a : R}, k * a = 0 ↔ a = 0 :=
    ⟨fun h => (mul_eq_zero h).resolve_left (ne_of_pos k0), fun h => by rw [h, mul_zero]⟩
  unfold OK
  rw [z, z]
  constructor
  · rintro (h | h | h | ⟨ρ, cl, rv, rw', e, m⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ⟨ρ, cl, rv, rw', mul_cancel (ne_of_pos k0) (by lin), ?_⟩))
      refine le_of_mul k0 ?_
      lin
  · rintro (h | h | h | ⟨ρ, cl, rv, rw', e, m⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ⟨ρ, cl, rv, rw', by lin [mulEQ e k], ?_⟩))
      lin [mul_le (le_of_lt k0) m]

/-- The tests of a labelled pose reduce to the three pair conditions. -/
theorem passes_pose (F : Fits K d) {t : Vec R} {a b c : Face} (hx : 0 ≤ t.x) (hy : 0 ≤ t.y)
    (hz : 0 ≤ t.z) (hh : d.height t = 1) (lab : Labels K t a b c) :
    Passes K d (pose d t a b c) ↔ OK K d .p12 a b t.x t.y 1 ∧ OK K d .p13 a c t.x t.z 1 ∧
      OK K d .p23 b c t.y t.z 1 := by
  have ge := height_ge F hx hy hz
  rw [hh] at ge
  have i12 := pair_iff F .p12 a b hx hy lab.1 lab.2.1 ge.1
  have i13 := pair_iff F .p13 a c hx hz lab.1 lab.2.2 ge.2.1
  have i23 := pair_iff F .p23 b c hy hz lab.2.1 lab.2.2 ge.2.2.1
  have ray : ∀ (i : Nat) (s : R) (f : Face), 0 ≤ s → s ≤ 1 → (0 < s → Kind K i f) →
      Ray K d i (s * d.u f) := by
    intro i s f h0 h1 k
    rcases eq_or_pos h0 with e | e
    · left
      rw [e]
      ext <;> simp only [mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] <;> ring
    · exact .inr ⟨f, k e, s, h0, h1, rfl⟩
  constructor
  · intro h
    exact ⟨i12.mp h.diff12, i13.mp h.diff13, i23.mp h.diff23⟩
  · intro h
    refine ⟨ray 1 _ _ hx (by lin) lab.1, ray 2 _ _ hy (by lin) lab.2.1,
      ray 3 _ _ hz (by lin) lab.2.2, ?_, ?_, ?_, ⟨hx, hy, hz, hh⟩,
      i12.mpr h.1, i13.mpr h.2.1, i23.mpr h.2.2⟩
    · show t.x = t.x * (d.u a).x
      rcases eq_or_pos hx with e | e
      · rw [e, zero_mul]
      · rw [F.gen.one _ (lab.1 e), mul_one]
    · show t.y = t.y * (d.u b).y
      rcases eq_or_pos hy with e | e
      · rw [e, zero_mul]
      · rw [F.gen.two _ (lab.2.1 e), mul_one]
    · show t.z = t.z * (d.u c).z
      rcases eq_or_pos hz with e | e
      · rw [e, zero_mul]
      · rw [F.gen.three _ (lab.2.2 e), mul_one]

theorem place_iff (F : Fits K d) {q : Pt R} (hs : Simplex q.m) (lab : Labels K q.m q.a q.b q.c) :
    Passes K d (place d q) ↔ OK K d .p12 q.a q.b q.m.x q.m.y (d.height q.m) ∧
      OK K d .p13 q.a q.c q.m.x q.m.z (d.height q.m) ∧
      OK K d .p23 q.b q.c q.m.y q.m.z (d.height q.m) := by
  have H0 := height_pos F hs
  have k0 := rec_pos H0
  have hk := mul_rec (ne_of_pos H0)
  have pos : ∀ {s : R}, 0 < rec' (d.height q.m) * s → 0 ≤ s → 0 < s := by
    intro s h g
    refine pos_of_ne g fun e => ?_
    rw [e, mul_zero] at h
    exact lt_irrefl _ h
  have i := passes_pose F (t := rec' (d.height q.m) * q.m) (a := q.a) (b := q.b) (c := q.c)
    (mul_nonneg (le_of_lt k0) hs.1) (mul_nonneg (le_of_lt k0) hs.2.1)
    (mul_nonneg (le_of_lt k0) hs.2.2.1)
    (by rw [height_scale d (le_of_lt k0), ← hk]; ring)
    ⟨fun h => lab.1 (pos h hs.1), fun h => lab.2.1 (pos h hs.2.1), fun h => lab.2.2 (pos h hs.2.2.1)⟩
  unfold place
  rw [i]
  simp only [mul_x, mul_y, mul_z]
  rw [ok_scale k0 hk, ok_scale k0 hk, ok_scale k0 hk]

/-- Every pose that passes comes from a labelled point of the standard triangle. -/
theorem passes_form (F : Fits K d) {p : Pose R} (h : Passes K d p) :
    ∃ q : Pt R, Simplex q.m ∧ Labels K q.m q.a q.b q.c ∧ p = place d q := by
  obtain ⟨⟨U1x, U1y, U1z⟩, ⟨U2x, U2y, U2z⟩, ⟨U3x, U3y, U3z⟩, ⟨Cx, Cy, Cz⟩⟩ := p
  obtain ⟨r1, r2, r3, e1, e2, e3, ⟨hx, hy, hz, hh⟩, -, -, -⟩ := h
  simp only at e1 e2 e3 hx hy hz
  subst e1 e2 e3
  have f1 : ∃ a, (0 < Cx → Kind K 1 a) ∧ (⟨Cx, U1y, U1z⟩ : Vec R) = Cx * d.u a := by
    rcases r1 with e | ⟨v, k, x, x0, x1, e⟩
    · have := congrArg Vec.x e
      simp only [zero_x] at this
      refine ⟨[], fun h => absurd this (ne_of_pos h), ?_⟩
      rw [show (⟨Cx, U1y, U1z⟩ : Vec R) = 0 from e, this]
      ext <;> simp only [mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] <;> ring
    · have := congrArg Vec.x e
      simp only [mul_x] at this
      rw [F.gen.one v k, mul_one] at this
      exact ⟨v, fun _ => k, by rw [this]; rw [← this]; exact e.trans (by rw [this])⟩
  have f2 : ∃ b, (0 < Cy → Kind K 2 b) ∧ (⟨U2x, Cy, U2z⟩ : Vec R) = Cy * d.u b := by
    rcases r2 with e | ⟨v, k, x, x0, x1, e⟩
    · have := congrArg Vec.y e
      simp only [zero_y] at this
      refine ⟨[], fun h => absurd this (ne_of_pos h), ?_⟩
      rw [show (⟨U2x, Cy, U2z⟩ : Vec R) = 0 from e, this]
      ext <;> simp only [mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] <;> ring
    · have := congrArg Vec.y e
      simp only [mul_y] at this
      rw [F.gen.two v k, mul_one] at this
      exact ⟨v, fun _ => k, by rw [this]; rw [← this]; exact e.trans (by rw [this])⟩
  have f3 : ∃ c, (0 < Cz → Kind K 3 c) ∧ (⟨U3x, U3y, Cz⟩ : Vec R) = Cz * d.u c := by
    rcases r3 with e | ⟨v, k, x, x0, x1, e⟩
    · have := congrArg Vec.z e
      simp only [zero_z] at this
      refine ⟨[], fun h => absurd this (ne_of_pos h), ?_⟩
      rw [show (⟨U3x, U3y, Cz⟩ : Vec R) = 0 from e, this]
      ext <;> simp only [mul_x, mul_y, mul_z, zero_x, zero_y, zero_z] <;> ring
    · have := congrArg Vec.z e
      simp only [mul_z] at this
      rw [F.gen.three v k, mul_one] at this
      exact ⟨v, fun _ => k, by rw [this]; rw [← this]; exact e.trans (by rw [this])⟩
  obtain ⟨a, ka, ea⟩ := f1
  obtain ⟨b, kb, eb⟩ := f2
  obtain ⟨c, kc, ec⟩ := f3
  have sum0 : 0 ≤ Cx + Cy + Cz := by lin
  have sum : 0 < Cx + Cy + Cz := pos_of_ne sum0 fun e => by
    have t0 : (⟨Cx, Cy, Cz⟩ : Vec R) = (0 : R) * (⟨Cx, Cy, Cz⟩ : Vec R) := by
      ext <;> simp only [mul_x, mul_y, mul_z] <;> lin
    rw [t0, height_scale d (le_refl _), zero_mul] at hh
    exact ne_of_lt one_pos hh
  have k0 := rec_pos sum
  have hk := mul_rec (ne_of_pos sum)
  have hk' := mul_rec (ne_of_pos k0)
  have pos : ∀ {s : R}, 0 < rec' (Cx + Cy + Cz) * s → 0 ≤ s → 0 < s := by
    intro s h g
    refine pos_of_ne g fun e => ?_
    rw [e, mul_zero] at h
    exact lt_irrefl _ h
  refine ⟨⟨rec' (Cx + Cy + Cz) * (⟨Cx, Cy, Cz⟩ : Vec R), a, b, c⟩, ⟨mul_nonneg (le_of_lt k0) hx,
    mul_nonneg (le_of_lt k0) hy, mul_nonneg (le_of_lt k0) hz, ?_⟩,
    ⟨fun h => ka (pos h hx), fun h => kb (pos h hy), fun h => kc (pos h hz)⟩, ?_⟩
  · simp only [mul_x, mul_y, mul_z]
    lin
  · unfold place pose
    rw [height_scale d (le_of_lt k0), hh, mul_one]
    have back : ∀ s : R, rec' (rec' (Cx + Cy + Cz)) * (rec' (Cx + Cy + Cz) * s) = s := by
      intro s
      lin [mulEQ hk' s]
    simp only [mul_x, mul_y, mul_z, back]
    rw [ea, eb, ec]
    congr 1
    ext <;> simp only [mul_x, mul_y, mul_z, back]

/-- An extra arm. `top ρ f` has the wrong pair vertex and edge of `ρ` and starts at the
triangle `f`. `foot ρ f` has the wrong pair edge and triangle of `ρ` and starts at the vertex `f`. -/
inductive Spur (R : Type)
  | top (ρ : Rec R) (f : Face)
  | foot (ρ : Rec R) (f : Face)

/-- The face at which the arm is attached. -/
def Spur.base : Spur R → Face
  | .top _ f => f
  | .foot _ f => f

/-- The arm belongs to the mechanism. The third face is nested with both faces of the wrong pair. -/
def Spur.Ok (K : Complex) (d : Design R) : Spur R → Prop
  | .top ρ f => Clash K d.u .p12 ρ ∧ Kind K 3 f ∧ ρ.v ⊆ f ∧ ρ.w ⊆ f
  | .foot ρ f => Clash K d.u .p23 ρ ∧ Kind K 1 f ∧ f ⊆ ρ.v ∧ f ⊆ ρ.w

/-- The length of the arm, as a share of the way to the opposite side. -/
noncomputable def Spur.len (d : Design R) : Spur R → R
  | .top ρ _ => (1 + d.h) * rec' (d.h + d.e .p12 * ρ.m)
  | .foot ρ _ => rec' (d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s))

/-- The labelled point at the place `x` of the arm. -/
def Spur.point : Spur R → R → Pt R
  | .top ρ f, x => ⟨⟨ρ.s * x, (1 - ρ.s) * x, 1 - x⟩, ρ.v, ρ.w, f⟩
  | .foot ρ f, x => ⟨⟨1 - x, ρ.s * x, (1 - ρ.s) * x⟩, f, ρ.v, ρ.w⟩

theorem foot_pos (F : Fits K d) {ρ : Rec R} (cl : Clash K d.u .p23 ρ) :
    1 < d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s) := by
  have big := F.h23c _ cl
  have n0 := F.n0
  have n1 := F.n1
  have o := one_pos (R := R)
  have mu : d.h * min2 ρ.s (1 - ρ.s) ≤ d.h * 1 :=
    mul_le F.h0 (le_trans (min2_spec ρ.s (1 - ρ.s)).1 (le_of_lt cl.s1))
  have E1 := F.big _ _ cl
  have t1 : 1 + d.h ≤ d.top := by
    unfold Design.top
    lin [mul_nonneg (le_of_lt n0) (F.l0 .p12), mul_nonneg (le_of_lt n0) (F.l0 .p13)]
  have := mulLE (show d.n ≤ 1 by lin) (show 0 ≤ d.e .p23 * ρ.m by lin)
  lin

/-- Every arm has positive length and stops before the opposite side. -/
theorem spur_len (F : Fits K d) {S : Spur R} (h : S.Ok K d) : 0 < S.len d ∧ S.len d < 1 := by
  cases S with
  | top ρ f =>
    have o := one_pos (R := R)
    have big := F.big _ _ h.1
    have h0 := F.h0
    have p : 0 < d.h + d.e .p12 * ρ.m := by lin
    have q := rec_pos p
    have e := mul_rec (ne_of_pos p)
    show 0 < (1 + d.h) * rec' (d.h + d.e .p12 * ρ.m) ∧ (1 + d.h) * rec' (d.h + d.e .p12 * ρ.m) < 1
    have := mul_lt_left q big
    exact ⟨mul_pos (by lin) q, by lin⟩
  | foot ρ f =>
    have p := foot_pos F h.1
    have p0 : 0 < d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s) := by lin
    have q := rec_pos p0
    have e := mul_rec (ne_of_pos p0)
    refine ⟨q, ?_⟩
    show rec' (d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s)) < 1
    have := mul_lt_left q p
    lin

theorem top_len (F : Fits K d) {ρ : Rec R} (cl : Clash K d.u .p12 ρ) (f : Face) {x : R} :
    x ≤ Spur.len d (.top ρ f) ↔ x * (d.h + d.e .p12 * ρ.m) ≤ 1 + d.h := by
  have big := F.big _ _ cl
  have h0 := F.h0
  have o := one_pos (R := R)
  have p : 0 < d.h + d.e .p12 * ρ.m := by lin
  have q := rec_pos p
  have e := mul_rec (ne_of_pos p)
  show x ≤ (1 + d.h) * rec' (d.h + d.e .p12 * ρ.m) ↔ _
  constructor <;> intro k
  · lin [mul_le (le_of_lt p) k, mulEQ e (1 + d.h)]
  · lin [mul_le (le_of_lt q) k, mulEQ e x]

theorem foot_len (F : Fits K d) {ρ : Rec R} (cl : Clash K d.u .p23 ρ) (f : Face) {x : R} :
    x ≤ Spur.len d (.foot ρ f) ↔ x * (d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s)) ≤ 1 := by
  have o := one_pos (R := R)
  have p := foot_pos F cl
  have p0 : 0 < d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s) := by lin
  have q := rec_pos p0
  have e := mul_rec (ne_of_pos p0)
  show x ≤ rec' (d.e .p23 * ρ.m - d.h * min2 ρ.s (1 - ρ.s)) ↔ _
  constructor <;> intro k
  · lin [mul_le (le_of_lt p0) k]
  · lin [mul_le (le_of_lt q) k, mulEQ e x]

theorem spur_simplex {S : Spur R} (h : S.Ok K d) {x : R} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Simplex (S.point x).m ∧ Labels K (S.point x).m (S.point x).a (S.point x).b (S.point x).c := by
  cases S with
  | top ρ f =>
    have s0 := h.1.s0
    have s1 := pos_sub h.1.s1
    refine ⟨⟨mul_nonneg (le_of_lt s0) h0, mul_nonneg (le_of_lt s1) h0, by
      show 0 ≤ 1 - x
      lin, by
      show ρ.s * x + (1 - ρ.s) * x + (1 - x) = 1
      ring⟩, fun _ => h.1.kv, fun _ => h.1.kw, fun _ => h.2.1⟩
  | foot ρ f =>
    have s0 := h.1.s0
    have s1 := pos_sub h.1.s1
    refine ⟨⟨by
      show 0 ≤ 1 - x
      lin, mul_nonneg (le_of_lt s0) h0, mul_nonneg (le_of_lt s1) h0, by
      show 1 - x + ρ.s * x + (1 - ρ.s) * x = 1
      ring⟩, fun _ => h.2.1, fun _ => h.1.kv, fun _ => h.1.kw⟩

/-- The point `q` lies on an arm. -/
def OnSpur (K : Complex) (d : Design R) (q : Pt R) : Prop :=
  ∃ S : Spur R, S.Ok K d ∧ ∃ x, 0 ≤ x ∧ x ≤ S.len d ∧ q = S.point x

/-- The three pair conditions hold exactly on the complex and on the arms. -/
theorem classify (F : Fits K d) {q : Pt R} (hs : Simplex q.m) (lab : Labels K q.m q.a q.b q.c) :
    Passes K d (place d q) ↔ InComplex K q ∨ OnSpur K d q := by
  rw [place_iff F hs lab]
  constructor
  · rintro ⟨o12, o13, o23⟩
    obtain ⟨⟨mx, my, mz⟩, a, b, c⟩ := q
    have hs' := hs
    obtain ⟨hx, hy, hz, sum⟩ := hs'
    simp only at hx hy hz sum lab o12 o13 o23
    unfold OK at o12 o13 o23
    rcases Classical.em (0 < my → 0 < mz → b ⊆ c) with g23 | g23
    · rcases Classical.em (0 < mx → 0 < my → a ⊆ b) with g12 | g12
      · rcases Classical.em (0 < mx → 0 < mz → a ⊆ c) with g13 | g13
        · exact .inl ⟨hs, lab, g12, g13, g23⟩
        · exfalso
          have x0 : 0 < mx := Classical.byContradiction fun k => g13 fun h => absurd h k
          have z0 : 0 < mz := Classical.byContradiction fun k => g13 fun _ h => absurd h k
          have ac : ¬ a ⊆ c := fun k => g13 fun _ _ => k
          rcases eq_or_pos hy with y0 | y0
          · rcases o13 with e | e | e | ⟨ρ, cl, rfl, rfl, e, m⟩
            · exact ne_of_pos x0 e
            · exact ne_of_pos z0 e
            · exact ac e
            · exact side13 F hs cl e y0 m
          · exact ac fun _ h => g23 y0 z0 (g12 x0 y0 h)
      · have x0 : 0 < mx := Classical.byContradiction fun k => g12 fun h => absurd h k
        have y0 : 0 < my := Classical.byContradiction fun k => g12 fun _ h => absurd h k
        have ab : ¬ a ⊆ b := fun k => g12 fun _ _ => k
        rcases o12 with e | e | e | ⟨ρ, cl, rfl, rfl, e, m⟩
        · exact absurd e (ne_of_pos x0)
        · exact absurd e (ne_of_pos y0)
        · exact absurd e ab
        rcases eq_or_pos hz with z0 | z0
        · exact (side12 F hs cl e z0 m).elim
        have ac : ρ.v ⊆ c := by
          rcases o13 with e' | e' | e' | ⟨ρ', cl', -, -, e', m'⟩
          · exact absurd e' (ne_of_pos x0)
          · exact absurd e' (ne_of_pos z0)
          · exact e'
          · exact (two12 F hs cl cl' e e' m').elim
        refine .inr ⟨.top ρ c, ⟨cl, lab.2.2 z0, ac, g23 y0 z0⟩, mx + my, by lin, ?_, ?_⟩
        · rw [top_len F cl]
          refine (arm12 F cl (by lin) (by lin)).mp ?_
          have q : (⟨ρ.s * (mx + my), (1 - ρ.s) * (mx + my), 1 - (mx + my)⟩ : Vec R) = ⟨mx, my, mz⟩ := by
            ext <;> simp only <;> lin
          rw [q]
          exact m
        · show (⟨⟨mx, my, mz⟩, ρ.v, ρ.w, c⟩ : Pt R) =
            ⟨⟨ρ.s * (mx + my), (1 - ρ.s) * (mx + my), 1 - (mx + my)⟩, ρ.v, ρ.w, c⟩
          congr 1
          ext <;> simp only <;> lin
    · have y0 : 0 < my := Classical.byContradiction fun k => g23 fun h => absurd h k
      have z0 : 0 < mz := Classical.byContradiction fun k => g23 fun _ h => absurd h k
      have bc : ¬ b ⊆ c := fun k => g23 fun _ _ => k
      rcases o23 with e | e | e | ⟨ρ, cl, rfl, rfl, e, m⟩
      · exact absurd e (ne_of_pos y0)
      · exact absurd e (ne_of_pos z0)
      · exact absurd e bc
      have two := two23 F hs cl e m
      rcases eq_or_pos hx with x0 | x0
      · exact (side23 F hs cl e x0 m).elim
      have ab : a ⊆ ρ.v := by
        rcases o12 with e' | e' | e' | ⟨ρ', cl', -, -, e', _⟩
        · exact absurd e' (ne_of_pos x0)
        · exact absurd e' (ne_of_pos y0)
        · exact e'
        · exact absurd e' (two.1 ρ' cl')
      have ac : a ⊆ ρ.w := by
        rcases o13 with e' | e' | e' | ⟨ρ', cl', -, -, e', _⟩
        · exact absurd e' (ne_of_pos x0)
        · exact absurd e' (ne_of_pos z0)
        · exact e'
        · exact absurd e' (two.2 ρ' cl')
      refine .inr ⟨.foot ρ a, ⟨cl, lab.1 x0, ab, ac⟩, my + mz, by lin, ?_, ?_⟩
      · rw [foot_len F cl]
        refine (arm23 F cl (by lin) (by lin)).mp ?_
        have q : (⟨1 - (my + mz), ρ.s * (my + mz), (1 - ρ.s) * (my + mz)⟩ : Vec R) = ⟨mx, my, mz⟩ := by
          ext <;> simp only <;> lin
        rw [q]
        exact m
      · show (⟨⟨mx, my, mz⟩, a, ρ.v, ρ.w⟩ : Pt R) =
          ⟨⟨1 - (my + mz), ρ.s * (my + mz), (1 - ρ.s) * (my + mz)⟩, a, ρ.v, ρ.w⟩
        congr 1
        ext <;> simp only <;> lin
  · rintro (⟨-, -, h12, h13, h23⟩ | ⟨S, ok, x, x0, x1, rfl⟩)
    · have good : ∀ {p : Pair} {v w : Face} {s t H : R}, 0 ≤ s → 0 ≤ t → (0 < s → 0 < t → v ⊆ w) →
          OK K d p v w s t H := by
        intro p v w s t H hs ht h
        rcases eq_or_pos hs with e | e
        · exact .inl e
        rcases eq_or_pos ht with f | f
        · exact .inr (.inl f)
        exact .inr (.inr (.inl (h e f)))
      exact ⟨good hs.1 hs.2.1 h12, good hs.1 hs.2.2.1 h13, good hs.2.1 hs.2.2.1 h23⟩
    · have l1 := (spur_len F ok).2
      cases S with
      | top ρ f =>
        refine ⟨.inr (.inr (.inr ⟨ρ, ok.1, rfl, rfl, ?_, ?_⟩)), .inr (.inr (.inl ok.2.2.1)),
          .inr (.inr (.inl ok.2.2.2))⟩
        · show (1 - ρ.s) * (ρ.s * x) = ρ.s * ((1 - ρ.s) * x)
          ring
        · show d.e .p12 * ρ.m * (ρ.s * x + (1 - ρ.s) * x) ≤ d.height ⟨ρ.s * x, (1 - ρ.s) * x, 1 - x⟩
          rw [show ρ.s * x + (1 - ρ.s) * x = x by ring]
          exact (arm12 F ok.1 x0 (by lin)).mpr ((top_len F ok.1 f).mp x1)
      | foot ρ f =>
        refine ⟨.inr (.inr (.inl ok.2.2.1)), .inr (.inr (.inl ok.2.2.2)),
          .inr (.inr (.inr ⟨ρ, ok.1, rfl, rfl, ?_, ?_⟩))⟩
        · show (1 - ρ.s) * (ρ.s * x) = ρ.s * ((1 - ρ.s) * x)
          ring
        · show d.e .p23 * ρ.m * (ρ.s * x + (1 - ρ.s) * x) ≤ d.height ⟨1 - x, ρ.s * x, (1 - ρ.s) * x⟩
          rw [show ρ.s * x + (1 - ρ.s) * x = x by ring]
          exact (arm23 F ok.1 x0 (by lin)).mpr ((foot_len F ok.1 f).mp x1)

/-- **The exact solution set.** A pose passes all tests exactly when it is the pose of a point of
the complex or the pose of a point on one of the arms. -/
theorem solution_set (F : Fits K d) (p : Pose R) : Passes K d p ↔
    (∃ q, InComplex K q ∧ p = place d q) ∨
    ∃ S : Spur R, S.Ok K d ∧ ∃ x, 0 ≤ x ∧ x ≤ S.len d ∧ p = place d (S.point x) := by
  constructor
  · intro h
    obtain ⟨q, hs, lab, rfl⟩ := passes_form F h
    rcases (classify F hs lab).mp h with k | ⟨S, ok, x, x0, x1, rfl⟩
    · exact .inl ⟨q, k, rfl⟩
    · exact .inr ⟨S, ok, x, x0, x1, rfl⟩
  · rintro (⟨q, h, rfl⟩ | ⟨S, ok, x, x0, x1, rfl⟩)
    · exact (classify F h.1 h.2.1).mpr (.inl h)
    · have l := (spur_len F ok).2
      have h := spur_simplex ok x0 (by lin)
      exact (classify F h.1 h.2).mpr (.inr ⟨S, ok, x, x0, x1, rfl⟩)

end Solutions
end FourMovers

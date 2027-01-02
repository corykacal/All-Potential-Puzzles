-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import FMf
namespace FourMovers
open FourSelectors
variable {R : Type} [Num R]

/-! ## Travel

A play is a polygonal path of poses. Each straight piece consists of poses that pass all tests.
The reading of a pose is the point of the complex that it shows. On an arm this is the corner
where the arm starts. Travel is measured on the reading, as half of the sum of the changes of all
masses. So an edge has length one. -/

section Travel
variable {K : Complex} {d : Design R}

/-- The pose at the share `t` of the straight way from `p` to `q`. -/
def line (p q : Pose R) (t : R) : Pose R :=
  let g := fun a b : Vec R => (⟨(1 - t) * a.x + t * b.x, (1 - t) * a.y + t * b.y, (1 - t) * a.z + t * b.z⟩ : Vec R)
  ⟨g p.U1 q.U1, g p.U2 q.U2, g p.U3 q.U3, g p.C q.C⟩

/-- All four movers go straight from `p` to `q`, at speeds in a fixed ratio, and pass all tests
on the way. -/
def Straight (K : Complex) (d : Design R) (p q : Pose R) : Prop :=
  ∀ t, 0 ≤ t → t ≤ 1 → Passes K d (line p q t)

/-- The pose `p` shows the point `q` of the complex. -/
def Reads (K : Complex) (d : Design R) (p : Pose R) (q : Pt R) : Prop :=
  InComplex K q ∧ (p = place d q ∨
    ∃ S : Spur R, S.Ok K d ∧ ∃ x, 0 ≤ x ∧ x ≤ S.len d ∧ p = place d (S.point x) ∧ q = corner S.base)

theorem reads_exists (F : Fits K d) {p : Pose R} (h : Passes K d p) : ∃ q, Reads K d p q := by
  rcases (solution_set F p).mp h with ⟨q, hq, e⟩ | ⟨S, ok, x, x0, x1, e⟩
  · exact ⟨q, hq, .inl e⟩
  · exact ⟨_, corner_in (spur_base ok), .inr ⟨S, ok, x, x0, x1, e, rfl⟩⟩

theorem spur_zero {S : Spur R} (ok : S.Ok K d) : place d (S.point 0) = place d (corner S.base) :=
  place_same (spur_simplex ok (le_refl _) (le_of_lt one_pos)).1 (spur_start ok)

theorem reads_unique (F : Fits K d) {p : Pose R} {q q' : Pt R} (h : Reads K d p q)
    (h' : Reads K d p q') : Same q q' := by
  obtain ⟨hq, h⟩ := h
  obtain ⟨hq', h'⟩ := h'
  have inj := fun e : place d q = place d q' => place_inj F hq.1 hq.2.1 hq'.1 hq'.2.1 e
  rcases h with e | ⟨S, ok, x, x0, x1, e, rfl⟩ <;> rcases h' with e' | ⟨S', ok', x', x0', x1', e', rfl⟩
  · exact inj (e.symm.trans e')
  · rcases eq_or_pos x0' with z | z
    · rw [z, spur_zero ok'] at e'
      exact inj (e.symm.trans e')
    · exact absurd (e.symm.trans e') (spur_off F ok' z x1' hq)
  · rcases eq_or_pos x0 with z | z
    · rw [z, spur_zero ok] at e
      exact inj (e.symm.trans e')
    · exact absurd (e'.symm.trans e) (spur_off F ok z x1 hq')
  · rcases eq_or_pos x0 with z | z
    · rw [z, spur_zero ok] at e
      rcases eq_or_pos x0' with z' | z'
      · rw [z', spur_zero ok'] at e'
        exact inj (e.symm.trans e')
      · exact absurd (e.symm.trans e') (spur_off F ok' z' x1' hq)
    · have b := (spur_meet F ok ok' z x1 x0' x1' (e.symm.trans e')).2.1
      rw [b]
      exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

open Classical in
/-- The point of the complex that a pose shows. -/
noncomputable def reading (K : Complex) (d : Design R) (p : Pose R) : Pt R :=
  if h : ∃ q, Reads K d p q then choose h else ⟨0, [], [], []⟩

theorem reading_spec (F : Fits K d) {p : Pose R} (h : Passes K d p) : Reads K d p (reading K d p) := by
  unfold reading
  rw [dif_pos (reads_exists F h)]
  exact Classical.choose_spec (reads_exists F h)

/-- The distance of two numbers. -/
noncomputable def dist (s t : R) : R := max2 (s - t) (t - s)

/-- The change of the mass on one size. Masses on different faces do not cancel. -/
noncomputable def change (f g : Face) (s t : R) : R := if f = g then dist s t else s + t

/-- Half of the sum of all changes of masses. -/
noncomputable def away (q q' : Pt R) : R := half * (change q.a q'.a q.m.x q'.m.x +
  change q.b q'.b q.m.y q'.m.y + change q.c q'.c q.m.z q'.m.z)

/-- Two points lie in one simplex of the subdivision, with the corners `a, b, c`. -/
def Close (K : Complex) (q q' : Pt R) (a b c : Face) : Prop :=
  (0 < q.m.x → q.a = a) ∧ (0 < q'.m.x → q'.a = a) ∧ (0 < q.m.y → q.b = b) ∧ (0 < q'.m.y → q'.b = b) ∧
  (0 < q.m.z → q.c = c) ∧ (0 < q'.m.z → q'.c = c) ∧
  ((0 < q.m.x ∨ 0 < q'.m.x) → (0 < q.m.y ∨ 0 < q'.m.y) → a ⊆ b) ∧
  ((0 < q.m.x ∨ 0 < q'.m.x) → (0 < q.m.z ∨ 0 < q'.m.z) → a ⊆ c) ∧
  ((0 < q.m.y ∨ 0 < q'.m.y) → (0 < q.m.z ∨ 0 < q'.m.z) → b ⊆ c)

theorem close_same {q q' : Pt R} (h : InComplex K q) (e : Same q q') : Close K q q' q.a q.b q.c := by
  obtain ⟨em, ea, eb, ec⟩ := e
  obtain ⟨_, _, n1, n2, n3⟩ := h
  refine ⟨fun _ => rfl, fun k => (ea (em ▸ k)).symm, fun _ => rfl, fun k => (eb (em ▸ k)).symm,
    fun _ => rfl, fun k => (ec (em ▸ k)).symm, ?_, ?_, ?_⟩
  · rw [← em]
    exact fun h g => n1 (h.elim id id) (g.elim id id)
  · rw [← em]
    exact fun h g => n2 (h.elim id id) (g.elim id id)
  · rw [← em]
    exact fun h g => n3 (h.elim id id) (g.elim id id)

/-- Every pose that passes is a selector pose with strokes on a surface of height one. -/
theorem passes_strokes (F : Fits K d) {p : Pose R} (h : Passes K d p) : ∃ t a b c,
    p = pose d t a b c ∧ 0 ≤ t.x ∧ 0 ≤ t.y ∧ 0 ≤ t.z ∧ Labels K t a b c ∧
    ∃ k : R, 0 < k ∧ Simplex (k * t) ∧ p = place d ⟨k * t, a, b, c⟩ := by
  obtain ⟨q, hs, lab, e⟩ := passes_form F h
  have H := height_pos F hs
  have k0 := rec_pos H
  have hk := mul_rec (ne_of_pos H)
  have pos : ∀ {s : R}, 0 < rec' (d.height q.m) * s → 0 ≤ s → 0 < s := by
    intro s h g
    refine pos_of_ne g fun e => ?_
    rw [e, mul_zero] at h
    exact lt_irrefl _ h
  have back : d.height q.m * (rec' (d.height q.m) * q.m) = q.m := by
    ext <;> simp only [mul_x, mul_y, mul_z]
    · lin [mulEQ hk q.m.x]
    · lin [mulEQ hk q.m.y]
    · lin [mulEQ hk q.m.z]
  refine ⟨rec' (d.height q.m) * q.m, q.a, q.b, q.c, e, mul_nonneg (le_of_lt k0) hs.1,
    mul_nonneg (le_of_lt k0) hs.2.1, mul_nonneg (le_of_lt k0) hs.2.2.1,
    ⟨fun h => lab.1 (pos h hs.1), fun h => lab.2.1 (pos h hs.2.1), fun h => lab.2.2 (pos h hs.2.2.1)⟩,
    d.height q.m, H, ?_, ?_⟩
  · rw [back]; exact hs
  · rw [back]; exact e

/-- If two strokes of one selector and their middle are strokes on single faces, then the face is
the same. -/
theorem same_face (F : Fits K d) {i : Nat} {s s' r : R} {f f' g : Face} (h0 : 0 ≤ s) (h0' : 0 ≤ s')
    (r0 : 0 ≤ r) (kf : 0 < s → Kind K i f) (kf' : 0 < s' → Kind K i f') (kg : 0 < r → Kind K i g)
    (hr : 2 * r = s + s')
    (e1 : 2 * (r * (d.u g).x) = s * (d.u f).x + s' * (d.u f').x)
    (e2 : 2 * (r * (d.u g).y) = s * (d.u f).y + s' * (d.u f').y)
    (e3 : 2 * (r * (d.u g).z) = s * (d.u f).z + s' * (d.u f').z) :
    (0 < s → f = g) ∧ (0 < s' → f' = g) := by
  have rp : 0 < s ∨ 0 < s' → 0 < r := by
    rintro (h | h) <;> lin
  have two : ∀ {s s' : R} {f f' : Face}, 0 < s → s' = 0 → (0 < s → Kind K i f) → 2 * r = s + s' →
      2 * (r * (d.u g).x) = s * (d.u f).x + s' * (d.u f').x →
      2 * (r * (d.u g).y) = s * (d.u f).y + s' * (d.u f').y →
      2 * (r * (d.u g).z) = s * (d.u f).z + s' * (d.u f').z → f = g := by
    intro s s' f f' h z kf hr e1 e2 e3
    refine Classical.byContradiction fun ne => ?_
    have hr0 : 0 < r := by lin
    rw [z] at e1 e2 e3
    have := F.gen.ind2 f (kf h).1 g (kg hr0).1 ne s (2 * r) (by
      ext <;> simp only [mul_x, mul_y, mul_z] <;> lin)
    exact ne_of_pos h this.1
  rcases eq_or_pos h0 with z | z
  · exact ⟨fun h => absurd z (ne_of_pos h), fun h => two (f' := f) h z kf' (by lin) (by lin) (by lin) (by lin)⟩
  rcases eq_or_pos h0' with z' | z'
  · exact ⟨fun h => two h z' kf hr e1 e2 e3, fun h => absurd z' (ne_of_pos h)⟩
  have hr0 := rp (.inl z)
  have both : ∀ {s s' : R} {f f' : Face}, 0 < s → 0 < s' → (0 < s → Kind K i f) → (0 < s' → Kind K i f') →
      2 * r = s + s' → 2 * (r * (d.u g).x) = s * (d.u f).x + s' * (d.u f').x →
      2 * (r * (d.u g).y) = s * (d.u f).y + s' * (d.u f').y →
      2 * (r * (d.u g).z) = s * (d.u f).z + s' * (d.u f').z → f = g := by
    intro s s' f f' h h' kf kf' hr e1 e2 e3
    refine Classical.byContradiction fun ne => ?_
    rcases Classical.em (f' = g) with k | k
    · subst k
      have := F.gen.ind2 f (kf h).1 f' (kg hr0).1 ne s (2 * r - s') (by
        ext <;> simp only [mul_x, mul_y, mul_z] <;> lin)
      exact ne_of_pos h this.1
    · rcases Classical.em (f = f') with l | l
      · subst l
        have := F.gen.ind2 f (kf h).1 g (kg hr0).1 ne (s + s') (2 * r) (by
          ext <;> simp only [mul_x, mul_y, mul_z] <;> lin)
        have := this.1
        lin
      · have := det_zero (a := s) (b := s') (c := -(2 * r))
          (F.gen.ind3 f (kf h).1 f' (kf' h').1 g (kg hr0).1 l ne k) (by lin) (by lin) (by lin)
        exact ne_of_pos h this.1
  exact ⟨fun _ => both z z' kf kf' hr e1 e2 e3,
    fun _ => both z' z kf' kf (by lin) (by lin) (by lin) (by lin)⟩

/-- One of finitely many linear functions vanishes everywhere if at every place between zero and
one some function of the list vanishes. -/
theorem linear_zero (L : List (R × R)) (h : ∀ t : R, 0 < t → t < 1 → ∃ q ∈ L, q.1 + t * q.2 = 0) :
    ∃ q ∈ L, q.1 = 0 ∧ q.2 = 0 := by
  have bad : ∀ M : List (R × R), ∃ l : List R, ∀ q ∈ M, ¬ (q.1 = 0 ∧ q.2 = 0) →
      ∀ t, q.1 + t * q.2 = 0 → t ∈ l := by
    intro M
    induction M with
    | nil => exact ⟨[], fun _ h => absurd h (List.not_mem_nil _)⟩
    | cons q M ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨(0 - q.1) * rec' q.2 :: l, fun p hp np t ht => ?_⟩
      rcases List.mem_cons.mp hp with e | e
      · subst e
        rcases Classical.em (p.2 = 0) with z | z
        · rw [z] at ht
          exact absurd ⟨by lin, z⟩ np
        · have k := mul_rec z
          have : t = (0 - p.1) * rec' p.2 := by
            refine mul_cancel z ?_
            lin [mulEQ k p.1]
          rw [← this]
          exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (hl p e np t ht)
  obtain ⟨l, hl⟩ := bad L
  obtain ⟨t, t0, t1, tl⟩ := dodge l (one_pos (R := R))
  obtain ⟨q, hq, e⟩ := h t t0 t1
  exact ⟨q, hq, Classical.byContradiction fun n => tl (hl q hq n t e)⟩

/-- A pose on the line of an arm shows the corner of that arm. `i` tells whether the wrong pair is
vertex and edge or edge and triangle. -/
theorem arm_reads (F : Fits K d) {t : Vec R} {a b c : Face} (h : Passes K d (pose d t a b c))
    (hx : 0 ≤ t.x) (hy : 0 ≤ t.y) (hz : 0 ≤ t.z) (lab : Labels K t a b c) {k : R} (k0 : 0 < k)
    (hk : Simplex (k * t)) (e : pose d t a b c = place d ⟨k * t, a, b, c⟩) :
    (¬ a ⊆ b → (0 < t.x ↔ 0 < t.y) → c ∈ K.faces ∧ Reads K d (pose d t a b c) (corner c)) ∧
    (¬ b ⊆ c → (0 < t.y ↔ 0 < t.z) → a ∈ K.faces ∧ Reads K d (pose d t a b c) (corner a)) := by
  have up : ∀ {s : R}, 0 ≤ s → (0 < k * s ↔ 0 < s) := by
    intro s h
    refine ⟨fun g => pos_of_ne h fun z => ?_, mul_pos k0⟩
    rw [z, mul_zero] at g
    exact lt_irrefl _ g
  have lab' : Labels K (k * t) a b c :=
    ⟨fun h => lab.1 ((up hx).mp h), fun h => lab.2.1 ((up hy).mp h), fun h => lab.2.2 ((up hz).mp h)⟩
  have cls := (classify F (q := ⟨k * t, a, b, c⟩) hk lab').mp (e ▸ h)
  have sum : k * t.x + k * t.y + k * t.z = 1 := hk.2.2.2
  have o := one_pos (R := R)
  constructor
  · intro ab iff
    rcases eq_or_pos hx with x0 | x0
    · have y0 : t.y = 0 := (eq_or_pos hy).resolve_right fun h => absurd x0 (ne_of_pos (iff.mpr h))
      have z1 : k * t.z = 1 := by
        rw [x0, y0] at sum
        lin
      have zp : 0 < t.z := (up hz).mp (by rw [z1]; exact o)
      have kc := lab.2.2 zp
      refine ⟨kc.1, corner_in kc.1, .inl (e.trans (place_same hk ⟨?_, ?_, ?_, fun _ => rfl⟩))⟩
      · show k * t = (corner c).m
        unfold corner
        simp only [kc.2]
        ext <;> simp only [mul_x, mul_y, mul_z]
        · rw [x0, mul_zero]; rfl
        · rw [y0, mul_zero]; rfl
        · rw [z1]; rfl
      · exact fun h => absurd x0 (ne_of_pos ((up hx).mp h))
      · exact fun h => absurd y0 (ne_of_pos ((up hy).mp h))
    · have y0 := iff.mp x0
      rcases cls with q | ⟨S, ok, x, s0, s1, eq⟩
      · exact absurd (q.2.2.1 (mul_pos k0 x0) (mul_pos k0 y0)) ab
      · cases S with
        | top ρ f =>
          have ec : c = f := congrArg Pt.c eq
          subst ec
          exact ⟨ok.2.1.1, corner_in ok.2.1.1, .inr ⟨_, ok, x, s0, s1, by rw [e, eq], rfl⟩⟩
        | foot ρ f =>
          have ea : a = f := congrArg Pt.a eq
          have eb : b = ρ.v := congrArg Pt.b eq
          exact absurd (by rw [ea, eb]; exact ok.2.2.1) ab
  · intro bc iff
    rcases eq_or_pos hy with y0 | y0
    · have z0 : t.z = 0 := (eq_or_pos hz).resolve_right fun h => absurd y0 (ne_of_pos (iff.mpr h))
      have x1 : k * t.x = 1 := by
        rw [y0, z0] at sum
        lin
      have xp : 0 < t.x := (up hx).mp (by rw [x1]; exact o)
      have ka := lab.1 xp
      refine ⟨ka.1, corner_in ka.1, .inl (e.trans (place_same hk ⟨?_, fun _ => rfl, ?_, ?_⟩))⟩
      · show k * t = (corner a).m
        unfold corner
        simp only [ka.2]
        ext <;> simp only [mul_x, mul_y, mul_z]
        · rw [x1]; rfl
        · rw [y0, mul_zero]; rfl
        · rw [z0, mul_zero]; rfl
      · exact fun h => absurd y0 (ne_of_pos ((up hy).mp h))
      · exact fun h => absurd z0 (ne_of_pos ((up hz).mp h))
    · have z0 := iff.mp y0
      rcases cls with q | ⟨S, ok, x, s0, s1, eq⟩
      · exact absurd (q.2.2.2.2 (mul_pos k0 y0) (mul_pos k0 z0)) bc
      · cases S with
        | foot ρ f =>
          have ea : a = f := congrArg Pt.a eq
          subst ea
          exact ⟨ok.2.1.1, corner_in ok.2.1.1, .inr ⟨_, ok, x, s0, s1, by rw [e, eq], rfl⟩⟩
        | top ρ f =>
          have eb : b = ρ.w := congrArg Pt.b eq
          have ec : c = f := congrArg Pt.c eq
          exact absurd (by rw [eb, ec]; exact ok.2.2.2) bc

end Travel
end FourMovers

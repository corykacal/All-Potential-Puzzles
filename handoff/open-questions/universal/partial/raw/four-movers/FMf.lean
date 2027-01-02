-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import FMe
namespace FourMovers
open FourSelectors
variable {R : Type} [Num R]

/-! ## The copy of the complex and the way the arms are attached -/

section Shape
variable {K : Complex} {d : Design R}

/-- Two labelled points are the same point if they agree in the masses and in the faces of all
positive masses. -/
def Same (q q' : Pt R) : Prop :=
  q.m = q'.m ∧ (0 < q.m.x → q.a = q'.a) ∧ (0 < q.m.y → q.b = q'.b) ∧ (0 < q.m.z → q.c = q'.c)

theorem Same.symm {q q' : Pt R} (h : Same q q') : Same q' q := by
  obtain ⟨e, a, b, c⟩ := h
  exact ⟨e.symm, fun k => (a (e ▸ k)).symm, fun k => (b (e ▸ k)).symm, fun k => (c (e ▸ k)).symm⟩

theorem Same.trans {q q' q'' : Pt R} (h : Same q q') (g : Same q' q'') : Same q q'' := by
  obtain ⟨e, a, b, c⟩ := h
  obtain ⟨e', a', b', c'⟩ := g
  exact ⟨e.trans e', fun k => (a k).trans (a' (e ▸ k)), fun k => (b k).trans (b' (e ▸ k)),
    fun k => (c k).trans (c' (e ▸ k))⟩

theorem place_same {q q' : Pt R} (hs : Simplex q.m) (h : Same q q') : place d q = place d q' := by
  obtain ⟨e, a, b, c⟩ := h
  have same : ∀ (s : R) (f g : Face), 0 ≤ s → (0 < s → f = g) →
      rec' (d.height q'.m) * s * d.u f = rec' (d.height q'.m) * s * d.u g := by
    intro s f g h0 h
    rcases eq_or_pos h0 with k | k
    · rw [k, mul_zero]
      ext <;> simp only [mul_x, mul_y, mul_z] <;> ring
    · rw [h k]
  unfold place pose
  rw [← e]
  simp only [mul_x, mul_y, mul_z]
  rw [e] at hs a b c ⊢
  rw [same _ _ _ hs.1 a, same _ _ _ hs.2.1 b, same _ _ _ hs.2.2.1 c]

/-- Different labelled points give different poses. -/
theorem place_inj (F : Fits K d) {q q' : Pt R} (hs : Simplex q.m) (hlab : Labels K q.m q.a q.b q.c)
    (hs' : Simplex q'.m) (lab' : Labels K q'.m q'.a q'.b q'.c) (h : place d q = place d q') :
    Same q q' := by
  have k0 := rec_pos (height_pos F hs)
  have k0' := rec_pos (height_pos F hs')
  have h1 := congrArg Pose.U1 h
  have h2 := congrArg Pose.U2 h
  have h3 := congrArg Pose.U3 h
  have hc := congrArg Pose.C h
  simp only [place, pose] at h1 h2 h3 hc
  generalize rec' (d.height q.m) = k at *
  generalize rec' (d.height q'.m) = k' at *
  have cx := congrArg Vec.x hc
  have cy := congrArg Vec.y hc
  have cz := congrArg Vec.z hc
  simp only [mul_x, mul_y, mul_z] at cx cy cz h1 h2 h3
  have kk : k = k' := by lin [mulEQ hs.2.2.2 k, mulEQ hs'.2.2.2 k']
  subst kk
  have ex := mul_cancel (ne_of_pos k0) cx
  have ey := mul_cancel (ne_of_pos k0) cy
  have ez := mul_cancel (ne_of_pos k0) cz
  have lab : ∀ (i : Nat) (s s' : R) (f f' : Face), s = s' → (0 < s → Kind K i f) →
      (0 < s' → Kind K i f') → k * s * d.u f = k * s' * d.u f' → 0 < s → f = f' := by
    intro i s s' f f' e hf hf' eq h0
    refine Classical.byContradiction fun ne => ?_
    have := F.gen.ind2 f (hf h0).1 f' (hf' (e ▸ h0)).1 ne (k * s) (k * s') eq
    exact ne_of_pos (mul_pos k0 h0) this.1
  refine ⟨?_, lab 1 _ _ _ _ ex hlab.1 lab'.1 h1,
    lab 2 _ _ _ _ ey hlab.2.1 lab'.2.1 h2,
    lab 3 _ _ _ _ ez hlab.2.2 lab'.2.2 h3⟩
  ext
  · exact ex
  · exact ey
  · exact ez

/-- The corner of the subdivision that belongs to a face. -/
def corner (f : Face) : Pt R :=
  ⟨⟨if f.length = 1 then 1 else 0, if f.length = 2 then 1 else 0, if f.length = 3 then 1 else 0⟩, f, f, f⟩

theorem corner_cases {f : Face} (hf : f ∈ K.faces) :
    (Kind K 1 f ∧ (corner (R := R) f).m = ⟨1, 0, 0⟩) ∨ (Kind K 2 f ∧ (corner (R := R) f).m = ⟨0, 1, 0⟩) ∨
    (Kind K 3 f ∧ (corner (R := R) f).m = ⟨0, 0, 1⟩) := by
  have s := K.size f hf
  have : f.length = 1 ∨ f.length = 2 ∨ f.length = 3 := by omega
  unfold corner
  rcases this with e | e | e <;> simp only [e]
  · exact .inl ⟨⟨hf, e⟩, rfl⟩
  · exact .inr (.inl ⟨⟨hf, e⟩, rfl⟩)
  · exact .inr (.inr ⟨⟨hf, e⟩, rfl⟩)

theorem corner_in {f : Face} (hf : f ∈ K.faces) : InComplex K (corner (R := R) f) := by
  have o := one_pos (R := R)
  have l := le_refl (0 : R)
  refine ⟨?_, ?_, fun _ _ => List.Subset.refl f, fun _ _ => List.Subset.refl f,
    fun _ _ => List.Subset.refl f⟩
  · rcases corner_cases (R := R) hf with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact ⟨le_of_lt o, l, l, by show (1:R) + 0 + 0 = 1; ring⟩
    · exact ⟨l, le_of_lt o, l, by show (0:R) + 1 + 0 = 1; ring⟩
    · exact ⟨l, l, le_of_lt o, by show (0:R) + 0 + 1 = 1; ring⟩
  · rcases corner_cases (R := R) hf with ⟨k, e⟩ | ⟨k, e⟩ | ⟨k, e⟩ <;> rw [e]
    · exact ⟨fun _ => k, fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · exact ⟨fun h => absurd h (lt_irrefl _), fun _ => k, fun h => absurd h (lt_irrefl _)⟩
    · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _), fun _ => k⟩

theorem spur_base {S : Spur R} (h : S.Ok K d) : S.base ∈ K.faces := by
  cases S with
  | top ρ f => exact h.2.1.1
  | foot ρ f => exact h.2.1.1

/-- An arm starts at the corner of its base. -/
theorem spur_start {S : Spur R} (h : S.Ok K d) : Same (S.point 0) (corner S.base) := by
  cases S with
  | top ρ f =>
    have e : (corner (R := R) f).m = ⟨0, 0, 1⟩ := by
      unfold corner
      simp only [h.2.1.2]
      rfl
    have e' : (Spur.point (.top ρ f) 0 : Pt R).m = ⟨0, 0, 1⟩ := by
      show (⟨ρ.s * 0, (1 - ρ.s) * 0, 1 - 0⟩ : Vec R) = _
      ext <;> simp only <;> ring
    refine ⟨e'.trans e.symm, ?_, ?_, fun _ => rfl⟩ <;> rw [e'] <;> exact fun h => absurd h (lt_irrefl _)
  | foot ρ f =>
    have e : (corner (R := R) f).m = ⟨1, 0, 0⟩ := by
      unfold corner
      simp only [h.2.1.2]
      rfl
    have e' : (Spur.point (.foot ρ f) 0 : Pt R).m = ⟨1, 0, 0⟩ := by
      show (⟨1 - 0, ρ.s * 0, (1 - ρ.s) * 0⟩ : Vec R) = _
      ext <;> simp only <;> ring
    refine ⟨e'.trans e.symm, fun _ => rfl, ?_, ?_⟩ <;> rw [e'] <;> exact fun h => absurd h (lt_irrefl _)

/-- Beyond its start an arm has three positive masses. -/
theorem spur_inner (F : Fits K d) {S : Spur R} (h : S.Ok K d) {x : R} (x0 : 0 < x)
    (x1 : x ≤ S.len d) : 0 < (S.point x).m.x ∧ 0 < (S.point x).m.y ∧ 0 < (S.point x).m.z := by
  have l := (spur_len F h).2
  have z : 0 < 1 - x := by lin
  cases S with
  | top ρ f => exact ⟨mul_pos h.1.s0 x0, mul_pos (pos_sub h.1.s1) x0, z⟩
  | foot ρ f => exact ⟨z, mul_pos h.1.s0 x0, mul_pos (pos_sub h.1.s1) x0⟩

/-- Beyond its start an arm never meets the complex. -/
theorem spur_off (F : Fits K d) {S : Spur R} (h : S.Ok K d) {x : R} (x0 : 0 < x)
    (x1 : x ≤ S.len d) {q : Pt R} (hq : InComplex K q) : place d q ≠ place d (S.point x) := by
  intro e
  have l := (spur_len F h).2
  have s := spur_simplex h (le_of_lt x0) (show x ≤ 1 by lin)
  have p := spur_inner F h x0 x1
  obtain ⟨em, ea, eb, ec⟩ := place_inj F s.1 s.2 hq.1 hq.2.1 e.symm
  rw [em] at p ea eb ec
  have ea := ea p.1
  have eb := eb p.2.1
  have ec := ec p.2.2
  cases S with
  | top ρ f =>
    apply h.1.bad
    have := hq.2.2.1 p.1 p.2.1
    rw [← ea, ← eb] at this
    exact this
  | foot ρ f =>
    apply h.1.bad
    have := hq.2.2.2.2 p.2.1 p.2.2
    rw [← eb, ← ec] at this
    exact this

/-- Two arms that meet beyond the start of one of them run along the same line from the same
corner. The shorter one is then a part of the longer one. -/
theorem spur_meet (F : Fits K d) {S S' : Spur R} (h : S.Ok K d) (h' : S'.Ok K d) {x x' : R}
    (x0 : 0 < x) (x1 : x ≤ S.len d) (x0' : 0 ≤ x') (x1' : x' ≤ S'.len d)
    (e : place d (S.point x) = place d (S'.point x')) :
    x = x' ∧ S.base = S'.base ∧ S.point = S'.point := by
  have l := (spur_len F h).2
  have l' := (spur_len F h').2
  have s := spur_simplex h (le_of_lt x0) (show x ≤ 1 by lin)
  have s' := spur_simplex h' x0' (show x' ≤ 1 by lin)
  have p := spur_inner F h x0 x1
  obtain ⟨em, ea, eb, ec⟩ := place_inj F s.1 s.2 s'.1 s'.2 e
  have ea := ea p.1
  have eb := eb p.2.1
  have ec := ec p.2.2
  have ex := congrArg Vec.x em
  have ey := congrArg Vec.y em
  have ez := congrArg Vec.z em
  cases S with
  | top ρ f =>
    cases S' with
    | top ρ' f' =>
      have ex : ρ.s * x = ρ'.s * x' := ex
      have ey : (1 - ρ.s) * x = (1 - ρ'.s) * x' := ey
      have xx : x = x' := by lin
      subst xx
      have ss : ρ.s = ρ'.s := by
        have : x * ρ.s = x * ρ'.s := by lin
        exact mul_cancel (ne_of_pos x0) this
      have ea : ρ.v = ρ'.v := ea
      have eb : ρ.w = ρ'.w := eb
      have ec : f = f' := ec
      refine ⟨rfl, ec, ?_⟩
      funext y
      unfold Spur.point
      simp only [ss, ea, eb, ec]
    | foot ρ' f' =>
      have ea : ρ.v = f' := ea
      have eb : ρ.w = ρ'.v := eb
      exact absurd (by rw [ea, eb]; exact h'.2.2.1) h.1.bad
  | foot ρ f =>
    cases S' with
    | top ρ' f' =>
      have eb : ρ.v = ρ'.w := eb
      have ec : ρ.w = f' := ec
      exact absurd (by rw [eb, ec]; exact h'.2.2.2) h.1.bad
    | foot ρ' f' =>
      have ey : ρ.s * x = ρ'.s * x' := ey
      have ez : (1 - ρ.s) * x = (1 - ρ'.s) * x' := ez
      have xx : x = x' := by lin
      subst xx
      have ss : ρ.s = ρ'.s := by
        have : x * ρ.s = x * ρ'.s := by lin
        exact mul_cancel (ne_of_pos x0) this
      have ea : f = f' := ea
      have eb : ρ.v = ρ'.v := eb
      have ec : ρ.w = ρ'.w := ec
      refine ⟨rfl, ea, ?_⟩
      funext y
      unfold Spur.point
      simp only [ss, ea, eb, ec]

/-- **Four movers for every complex.** For every finite simplicial complex of dimension at most two
there are directions in the unit cube, sizes, and a finite list of arms such that

* the poses that pass all tests are the poses of the points of the complex and the points of
  the arms, and nothing else,
* different points of the complex have different poses,
* each arm has a positive length, starts at a corner of the complex and never meets the complex again,
* two arms that meet beyond their start run along the same line from the same corner. -/
theorem four_movers (K : Complex) : ∃ (d : Design R) (L : List (Spur R)), Box K d.u ∧ Fits K d ∧
    (∀ p, Passes K d p ↔ (∃ q, InComplex K q ∧ p = place d q) ∨
      ∃ S ∈ L, ∃ x, 0 ≤ x ∧ x ≤ S.len d ∧ p = place d (S.point x)) ∧
    (∀ q q', InComplex K q → InComplex K q' → (place d q = place d q' ↔ Same q q')) ∧
    (∀ S ∈ L, 0 < S.len d ∧ S.base ∈ K.faces ∧ place d (S.point 0) = place d (corner S.base) ∧
      ∀ x, 0 < x → x ≤ S.len d → ∀ q, InComplex K q → place d q ≠ place d (S.point x)) ∧
    (∀ S ∈ L, ∀ S' ∈ L, ∀ x x', 0 < x → x ≤ S.len d → 0 ≤ x' → x' ≤ S'.len d →
      place d (S.point x) = place d (S'.point x') → x = x' ∧ S.base = S'.base ∧ S.point = S'.point) := by
  obtain ⟨d, b, F⟩ := exists_mechanism (R := R) K
  obtain ⟨L, hL⟩ := spur_list F.gen
  refine ⟨d, L, b, F, fun p => ?_, fun q q' h h' => ?_, fun S hS => ?_, fun S hS S' hS' x x' => ?_⟩
  · rw [solution_set F]
    constructor
    · rintro (h | ⟨S, ok, h⟩)
      · exact .inl h
      · exact .inr ⟨S, (hL S).mpr ok, h⟩
    · rintro (h | ⟨S, ok, h⟩)
      · exact .inl h
      · exact .inr ⟨S, (hL S).mp ok, h⟩
  · exact ⟨place_inj F h.1 h.2.1 h'.1 h'.2.1, place_same h.1⟩
  · have ok := (hL S).mp hS
    exact ⟨(spur_len F ok).1, spur_base ok, place_same (spur_simplex ok (le_refl _)
      (le_of_lt one_pos)).1 (spur_start ok), fun x x0 x1 q hq => spur_off F ok x0 x1 hq⟩
  · exact spur_meet F ((hL S).mp hS) ((hL S').mp hS')

end Shape
end FourMovers

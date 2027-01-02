-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import FMd
namespace FourMovers
open FourSelectors
variable {R : Type} [Num R]

section Existence
variable {K : Complex}

theorem clash_ratio {u : Face → Vec R} {p : Pair} {ρ : Rec R} (c : Clash K u p ρ) :
    ρ.s * det (u ρ.v) (u ρ.a) (u ρ.b) = (1 - ρ.s) * det (u ρ.w) (u ρ.a) (u ρ.b) ∧
    ρ.r * det (u ρ.a) (u ρ.v) (u ρ.w) = (1 - ρ.r) * det (u ρ.b) (u ρ.v) (u ρ.w) := by
  have ex := congrArg Vec.x c.eq
  have ey := congrArg Vec.y c.eq
  have ez := congrArg Vec.z c.eq
  simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] at ex ey ez
  generalize u ρ.v = v at *
  generalize u ρ.w = w at *
  generalize u ρ.a = a at *
  generalize u ρ.b = b at *
  constructor
  · unfold det
    lin [mulEQ ex (a.y * b.z - a.z * b.y), mulEQ ey (a.x * b.z - a.z * b.x),
      mulEQ ez (a.x * b.y - a.y * b.x)]
  · refine mul_cancel (ne_of_pos c.m0) ?_
    unfold det
    lin [mulEQ ex (v.y * w.z - v.z * w.y), mulEQ ey (v.x * w.z - v.z * w.x),
      mulEQ ez (v.x * w.y - v.y * w.x)]

theorem mild2 {a b : Face} (ha : a ∈ K.faces) (hb : b ∈ K.faces) (h : a ≠ b) :
    Mild (R := R) K fun u => (u a).x * (u b).y - (u a).y * (u b).x := by
  obtain ⟨p, s, h2, _⟩ := plain_curve (R := R) K
  exact ⟨((Poly.px a).mul (Poly.py b)).sub ((Poly.py a).mul (Poly.px b)), p, s, h2 a ha b hb h⟩

theorem mild3 {a b c : Face} (ha : a ∈ K.faces) (hb : b ∈ K.faces) (hc : c ∈ K.faces)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : Mild (R := R) K fun u => det (u a) (u b) (u c) := by
  obtain ⟨p, s, _, h⟩ := plain_curve (R := R) K
  exact ⟨Poly.det a b c, p, s, h a ha b hb c hc h1 h2 h3⟩

/-- The demand that a share of a wrong pair differs from a share of a right pair. -/
def apartD (v w a b v' w' a' b' : Face) (u : Face → Vec R) : R :=
  det (u v) (u a) (u b) * det (u b') (u v') (u w') - det (u w) (u a) (u b) * det (u a') (u v') (u w')

theorem ne_mul {a b : R} (h : a ≠ 0) (g : b ≠ 0) : a * b ≠ 0 := fun k => (mul_eq_zero k).elim h g

theorem mild_apart {i j : Nat} (ij : i ≠ j) {v w a b v' w' a' b' : Face}
    (kv : Kind K i v) (kw : Kind K j w) (ka : Kind K i a) (kb : Kind K j b)
    (kv' : Kind K i v') (kw' : Kind K j w') (ka' : Kind K i a') (kb' : Kind K j b')
    (va : v ≠ a) (wb : w ≠ b) (va' : v' ≠ a') (wb' : w' ≠ b') (bad : ¬ v ⊆ w) (good : a' ⊆ b') :
    Mild (R := R) K (apartD v w a b v' w' a' b') := by
  have ne {f g : Face} (hf : Kind K i f) (hg : Kind K j g) : f ≠ g := kind_ne hf hg ij
  have en {f g : Face} (hf : Kind K j f) (hg : Kind K i g) : f ≠ g := kind_ne hf hg (Ne.symm ij)
  refine ⟨((Poly.det _ _ _).mul (Poly.det _ _ _)).sub ((Poly.det _ _ _).mul (Poly.det _ _ _)), ?_⟩
  rcases Classical.em ((a' = v ∨ a' = a ∨ a' = b) ∧ (v' = v ∨ v' = a ∨ v' = b) ∧
    (w' = v ∨ w' = a ∨ w' = b)) with ⟨h1, _, h3⟩ | out
  · -- the same three faces: bend the other triple
    have g1 : a' = v ∨ a' = a := h1.imp id fun h => h.resolve_right (ne ka' kb)
    have g3 : w' = b := (h3.resolve_left (en kw' kv)).resolve_left (en kw' ka)
    subst g3
    obtain ⟨p, s, z, h⟩ := bent_curve (R := R) K (en kw ka) wb (ne ka kb)
    refine ⟨p, s, ?_⟩
    have V := h v kv.1 a ka.1 w' kb.1 va (ne kv kb) (ne ka kb)
      (.inl fun o => o.elim (ne kv kw) fun o => o.elim va (ne kv kb))
    have B := h b' kb'.1 v' kv'.1 w' kb.1 (en kb' kv') (Ne.symm wb') (ne kv' kb) (by
      rcases Classical.em (b' = w) with e | e
      · refine .inr (.inl fun o => ?_)
        have v'a : v' = a := (o.resolve_left (ne kv' kw)).resolve_right (ne kv' kb)
        have a'v : a' = v := g1.resolve_right fun k => va' (by rw [v'a, k])
        exact bad (by rw [← a'v, ← e]; exact good)
      · exact .inl fun o => o.elim e fun o => o.elim (en kb' ka) (Ne.symm wb'))
    unfold apartD
    rw [z, zero_mul]
    intro k
    exact ne_mul V B (by lin)
  · obtain ⟨p, s, z, h⟩ := bent_curve (R := R) K va (ne kv kb) (ne ka kb)
    refine ⟨p, s, ?_⟩
    have W := h w kw.1 a ka.1 b kb.1 (en kw ka) wb (ne ka kb)
      (.inl fun o => o.elim (en kw kv) fun o => o.elim (en kw ka) wb)
    have A := h a' ka'.1 v' kv'.1 w' kw'.1 (Ne.symm va') (ne ka' kw') (ne kv' kw') (by
      refine Classical.byContradiction fun k => out ⟨?_, ?_, ?_⟩
      · exact Classical.byContradiction fun o => k (.inl o)
      · exact Classical.byContradiction fun o => k (.inr (.inl o))
      · exact Classical.byContradiction fun o => k (.inr (.inr o)))
    unfold apartD
    rw [z, zero_mul]
    intro k
    exact ne_mul W A (by lin)

/-- The demand that three lines of the three pairs do not meet. -/
def freeD (v w a b v' w' a' b' v'' w'' a'' b'' : Face) (u : Face → Vec R) : R :=
  det (u v) (u a) (u b) * (det (u w') (u a') (u b') * det (u a'') (u v'') (u w'')) -
    det (u b'') (u v'') (u w'') * (det (u w) (u a) (u b) * det (u v') (u a') (u b'))

theorem mild_free {v w a b v' w' a' b' v'' w'' a'' b'' : Face}
    (kv : Kind K 1 v) (kw : Kind K 2 w) (ka : Kind K 1 a) (kb : Kind K 2 b)
    (kv' : Kind K 1 v') (ka' : Kind K 1 a') (kb' : Kind K 3 b')
    (kv'' : Kind K 2 v'') (kw'' : Kind K 3 w'') (kb'' : Kind K 3 b'')
    (va : v ≠ a) (wb : w ≠ b) (va' : v' ≠ a') (wb'' : w'' ≠ b'') :
    Mild (R := R) K (freeD v w a b v' w' a' b' v'' w'' a'' b'') := by
  have ne {i j : Nat} {f g : Face} (hf : Kind K i f) (hg : Kind K j g) (h : i ≠ j := by decide) :
    f ≠ g := kind_ne hf hg h
  refine ⟨((Poly.det _ _ _).mul ((Poly.det _ _ _).mul (Poly.det _ _ _))).sub
    ((Poly.det _ _ _).mul ((Poly.det _ _ _).mul (Poly.det _ _ _))), ?_⟩
  obtain ⟨p, s, z, h⟩ := bent_curve (R := R) K va (ne kv kb) (ne ka kb)
  refine ⟨p, s, ?_⟩
  have W := h w kw.1 a ka.1 b kb.1 (ne kw ka) wb (ne ka kb)
    (.inl fun o => o.elim (ne kw kv) fun o => o.elim (ne kw ka) wb)
  have V' := h v' kv'.1 a' ka'.1 b' kb'.1 va' (ne kv' kb') (ne ka' kb')
    (.inr (.inr fun o => o.elim (ne kb' kv) fun o => o.elim (ne kb' ka) (ne kb' kb)))
  have B := h b'' kb''.1 v'' kv''.1 w'' kw''.1 (ne kb'' kv'') (Ne.symm wb'') (ne kv'' kw'')
    (.inl fun o => o.elim (ne kb'' kv) fun o => o.elim (ne kb'' ka) (ne kb'' kb))
  unfold freeD
  rw [z, zero_mul]
  intro k
  exact ne_mul B (ne_mul W V') (by lin)

open Classical in
theorem collect {I : Type} (Q : List I) (f : I → (Face → Vec R) → R) :
    ∃ L : List ((Face → Vec R) → R), (∀ g ∈ L, Mild K g) ∧ ∀ i ∈ Q, Mild K (f i) → f i ∈ L :=
  ⟨(Q.map f).filter fun g => decide (Mild K g), fun g h => by
    rw [List.mem_filter, decide_eq_true_eq] at h
    exact h.2, fun i hi m => by
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨List.mem_map.mpr ⟨i, hi, rfl⟩, m⟩⟩

/-- **Generic directions exist** for every complex, with all coordinates positive and at most one. -/
theorem exists_generic (K : Complex) : ∃ u : Face → Vec R, Box K u ∧ Generic K u := by
  have he := half_eq (R := R)
  have h0 := rec_pos (two_pos (R := R))
  have h1 : (half : R) < 1 := by
    show rec' 2 < (1 : R)
    have he : (2 : R) * rec' 2 = 1 := he
    lin
  let F2 := prod K.faces K.faces
  let F4 := prod F2 F2
  obtain ⟨L2, m2, i2⟩ := collect (R := R) (K := K) F2 fun q u =>
    (u q.1).x * (u q.2).y - (u q.1).y * (u q.2).x
  obtain ⟨L3, m3, i3⟩ := collect (R := R) (K := K) (prod K.faces F2) fun q u =>
    det (u q.1) (u q.2.1) (u q.2.2)
  obtain ⟨L8, m8, i8⟩ := collect (R := R) (K := K) (prod F4 F4) fun q =>
    apartD q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2
  obtain ⟨L12, m12, i12⟩ := collect (R := R) (K := K) (prod F4 (prod F4 F4)) fun q =>
    freeD q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1.1.1 q.2.1.1.2 q.2.1.2.1 q.2.1.2.2
      q.2.2.1.1 q.2.2.1.2 q.2.2.2.1 q.2.2.2.2
  let u0 : Face → Vec R := fun f => ⟨if f.length = 1 then 1 else half,
    if f.length = 2 then 1 else half, if f.length = 3 then 1 else half⟩
  have u0s : Slice K u0 := ⟨fun f k => if_pos k.2, fun f k => if_pos k.2, fun f k => if_pos k.2⟩
  have u0b : Box K u0 := by
    intro f _
    have pos : ∀ n : Nat, (0 : R) < if f.length = n then 1 else half := by
      intro n
      split
      · exact one_pos
      · exact h0
    refine ⟨⟨pos 1, pos 2, pos 3⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · show (if f.length = 1 then (1 : R) else half) < 1
      rw [if_neg h]; exact h1
    · show (if f.length = 2 then (1 : R) else half) < 1
      rw [if_neg h]; exact h1
    · show (if f.length = 3 then (1 : R) else half) < 1
      rw [if_neg h]; exact h1
  obtain ⟨u, us, ub, hu⟩ := together u0s u0b (L2 ++ L3 ++ L8 ++ L12) (by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · exact m2 g hg
        · exact m3 g hg
      · exact m8 g hg
    · exact m12 g hg)
  have ind3 : ∀ a ∈ K.faces, ∀ b ∈ K.faces, ∀ c ∈ K.faces, a ≠ b → a ≠ c → b ≠ c →
      det (u a) (u b) (u c) ≠ 0 := by
    intro a ha b hb c hc h1 h2 h3
    exact hu _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (i3 (a, (b, c)) (mem_prod ha (mem_prod hb hc)) (mild3 ha hb hc h1 h2 h3)))))
  have ind2 : ∀ a ∈ K.faces, ∀ b ∈ K.faces, a ≠ b → ∀ x y : R, x * u a = y * u b → x = 0 ∧ y = 0 := by
    intro a ha b hb h x y e
    have k := hu _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (i2 (a, b) (mem_prod ha hb) (mild2 ha hb h)))))
    have ex := congrArg Vec.x e
    have ey := congrArg Vec.y e
    simp only [mul_x, mul_y] at ex ey k
    constructor
    · refine (mul_eq_zero (a := (u a).x * (u b).y - (u a).y * (u b).x) ?_).resolve_left k
      lin [mulEQ ex (u b).y, mulEQ ey (u b).x]
    · refine (mul_eq_zero (a := (u a).x * (u b).y - (u a).y * (u b).x) ?_).resolve_left k
      lin [mulEQ ex (u a).y, mulEQ ey (u a).x]
  have diff {p : Pair} {ρ : Rec R} (c : Clash K u p ρ) := clash_ne ind3 c
  refine ⟨u, ub, us.1, us.2.1, us.2.2, ind2, ind3, ?_, ?_⟩
  · intro p ρ ρ' c c' e
    have k := hu _ (List.mem_append_left _ (List.mem_append_right _ (i8
      (((ρ.v, ρ.w), (ρ.a, ρ.b)), ((ρ'.v, ρ'.w), (ρ'.a, ρ'.b)))
      (mem_prod (mem_prod (mem_prod c.kv.1 c.kw.1) (mem_prod c.ka.1 c.kb.1))
        (mem_prod (mem_prod c'.kv.1 c'.kw.1) (mem_prod c'.ka.1 c'.kb.1)))
      (mild_apart (lo_ne_hi p) c.kv c.kw c.ka c.kb c'.kv c'.kw c'.ka c'.kb (diff c).1 (diff c).2
        (diff c').1 (diff c').2 c.bad c'.good))))
    apply k
    have a := (clash_ratio c).1
    have b := (clash_ratio c').2
    rw [← e] at b
    show apartD ρ.v ρ.w ρ.a ρ.b ρ'.v ρ'.w ρ'.a ρ'.b u = 0
    unfold apartD
    refine (mul_eq_zero (a := ρ.s) ?_).resolve_left (ne_of_pos c.s0)
    lin [mulEQ a (det (u ρ'.b) (u ρ'.v) (u ρ'.w)), mulEQ b (det (u ρ.w) (u ρ.a) (u ρ.b))]
  · intro ρ ρ' ρ'' c c' c'' e
    have k := hu _ (List.mem_append_right _ (i12
      (((ρ.v, ρ.w), (ρ.a, ρ.b)), (((ρ'.v, ρ'.w), (ρ'.a, ρ'.b)), ((ρ''.v, ρ''.w), (ρ''.a, ρ''.b))))
      (mem_prod (mem_prod (mem_prod c.kv.1 c.kw.1) (mem_prod c.ka.1 c.kb.1))
        (mem_prod (mem_prod (mem_prod c'.kv.1 c'.kw.1) (mem_prod c'.ka.1 c'.kb.1))
          (mem_prod (mem_prod c''.kv.1 c''.kw.1) (mem_prod c''.ka.1 c''.kb.1))))
      (mild_free c.kv c.kw c.ka c.kb c'.kv c'.ka c'.kb c''.kv c''.kw c''.kb (diff c).1 (diff c).2
        (diff c').1 (diff c'').2)))
    apply k
    have a := (clash_ratio c).1
    have b := (clash_ratio c').1
    have g := (clash_ratio c'').2
    show freeD ρ.v ρ.w ρ.a ρ.b ρ'.v ρ'.w ρ'.a ρ'.b ρ''.v ρ''.w ρ''.a ρ''.b u = 0
    unfold freeD
    generalize det (u ρ.v) (u ρ.a) (u ρ.b) = V at *
    generalize det (u ρ.w) (u ρ.a) (u ρ.b) = W at *
    generalize det (u ρ'.v) (u ρ'.a) (u ρ'.b) = V' at *
    generalize det (u ρ'.w) (u ρ'.a) (u ρ'.b) = W' at *
    generalize det (u ρ''.a) (u ρ''.v) (u ρ''.w) = A at *
    generalize det (u ρ''.b) (u ρ''.v) (u ρ''.w) = B at *
    refine (mul_eq_zero (a := ρ.s * (1 - ρ'.s) * ρ''.r) ?_).resolve_left
      (ne_mul (ne_mul (ne_of_pos c.s0) (ne_of_pos (pos_sub c'.s1))) (ne_of_pos c''.r0))
    have step1 : ρ.s * V * ((1 - ρ'.s) * W') * (ρ''.r * A) =
        (1 - ρ.s) * W * (ρ'.s * V') * ((1 - ρ''.r) * B) := by rw [a, ← b, g]
    have step2 := mulEQ e (W * (V' * B))
    lin

/-- **The mechanism exists.** Every complex has directions in the unit cube and sizes that fit. -/
theorem exists_mechanism (K : Complex) : ∃ d : Design R, Box K d.u ∧ Fits K d := by
  obtain ⟨u, b, g⟩ := exists_generic (R := R) K
  obtain ⟨d, rfl, f⟩ := exists_sizes g
  exact ⟨d, b, f⟩

end Existence
end FourMovers

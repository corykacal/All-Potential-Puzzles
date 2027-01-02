-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import FMb
namespace FourMovers
open FourSelectors
variable {R : Type} [Num R]

/-! ## There are finitely many arms and the sizes can be chosen -/

section Finite

def prod {A B : Type} (L : List A) (M : List B) : List (A × B) := L.bind fun a => M.map (Prod.mk a)

theorem mem_prod {A B : Type} {L : List A} {M : List B} {a : A} {b : B} (ha : a ∈ L) (hb : b ∈ M) :
    (a, b) ∈ prod L M :=
  List.mem_bind.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

open Classical in
theorem sublist {A : Type} (P : A → Prop) (L : List A) (h : ∀ a, P a → a ∈ L) :
    ∃ M : List A, ∀ a, a ∈ M ↔ P a :=
  ⟨L.filter fun a => decide (P a), fun a => by
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun p => ⟨h a p, p⟩⟩⟩

theorem fibers {A B : Type} (P : A → B → Prop) (uniq : ∀ a b b', P a b → P a b' → b = b') :
    ∀ L : List A, ∃ M : List (A × B), ∀ a b, a ∈ L → P a b → (a, b) ∈ M
  | [] => ⟨[], fun _ _ h => absurd h (List.not_mem_nil _)⟩
  | a :: L => by
    obtain ⟨M, h⟩ := fibers P uniq L
    rcases Classical.em (∃ b, P a b) with ⟨b, hb⟩ | n
    · refine ⟨(a, b) :: M, fun a' b' h' p => ?_⟩
      rcases List.mem_cons.mp h' with e | e
      · subst e
        rw [uniq _ _ _ p hb]
        exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (h a' b' e p)
    · refine ⟨M, fun a' b' h' p => ?_⟩
      rcases List.mem_cons.mp h' with e | e
      · subst e
        exact absurd ⟨b', p⟩ n
      · exact h a' b' e p

variable {K : Complex}

theorem clash_ne {u : Face → Vec R} (ind3 : ∀ a ∈ K.faces, ∀ b ∈ K.faces, ∀ c ∈ K.faces,
    a ≠ b → a ≠ c → b ≠ c → det (u a) (u b) (u c) ≠ 0) {p : Pair} {ρ : Rec R}
    (c : Clash K u p ρ) : ρ.v ≠ ρ.a ∧ ρ.w ≠ ρ.b := by
  have ex := congrArg Vec.x c.eq
  have ey := congrArg Vec.y c.eq
  have ez := congrArg Vec.z c.eq
  simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] at ex ey ez
  have nvw := kind_ne c.kv c.kw (lo_ne_hi p)
  have s0 := c.s0
  have s1 := pos_sub c.s1
  constructor
  · intro e
    rw [← e] at ex ey ez
    have wb : ρ.w ≠ ρ.b := fun f => c.bad (by rw [e, f]; exact c.good)
    have k := det_zero (a := ρ.s - ρ.m * ρ.r) (b := -(1 - ρ.s)) (c := ρ.m * (1 - ρ.r))
      (ind3 _ c.kv.1 _ c.kw.1 _ c.kb.1 nvw (kind_ne c.kv c.kb (lo_ne_hi p)) wb)
      (by lin) (by lin) (by lin)
    have := k.2.1
    lin
  · intro e
    rw [← e] at ex ey ez
    have va : ρ.v ≠ ρ.a := fun f => c.bad (by rw [e, f]; exact c.good)
    have k := det_zero (a := ρ.s) (b := ρ.m * (1 - ρ.r) - (1 - ρ.s)) (c := -(ρ.m * ρ.r))
      (ind3 _ c.kv.1 _ c.kw.1 _ c.ka.1 nvw va (kind_ne c.kw c.ka (Ne.symm (lo_ne_hi p))))
      (by lin) (by lin) (by lin)
    have := k.1
    lin

/-- The shares and the stroke of a wrong pair are fixed by the four faces. -/
theorem clash_unique {u : Face → Vec R} (G : Generic K u) {p : Pair} {v w a b : Face}
    {s r m s' r' m' : R} (c : Clash K u p ⟨v, w, a, b, s, r, m⟩)
    (c' : Clash K u p ⟨v, w, a, b, s', r', m'⟩) : s = s' ∧ r = r' ∧ m = m' := by
  have ne := clash_ne G.ind3 c
  have ex := congrArg Vec.x c.eq
  have ey := congrArg Vec.y c.eq
  have ez := congrArg Vec.z c.eq
  have ex' := congrArg Vec.x c'.eq
  have ey' := congrArg Vec.y c'.eq
  have ez' := congrArg Vec.z c'.eq
  simp only [sub_x, sub_y, sub_z, mul_x, mul_y, mul_z] at ex ey ez ex' ey' ez'
  have k := det_zero (a := s * (1 - s') - s' * (1 - s))
    (b := m' * r' * (1 - s) - m * r * (1 - s'))
    (c := m * (1 - r) * (1 - s') - m' * (1 - r') * (1 - s))
    (G.ind3 _ c.kv.1 _ c.ka.1 _ c.kb.1 ne.1 (kind_ne c.kv c.kb (lo_ne_hi p))
      (kind_ne c.ka c.kb (lo_ne_hi p)))
    (by lin [mulEQ ex (1 - s'), mulEQ ex' (1 - s)]) (by lin [mulEQ ey (1 - s'), mulEQ ey' (1 - s)])
    (by lin [mulEQ ez (1 - s'), mulEQ ez' (1 - s)])
  have es : s = s' := by lin [k.1]
  subst es
  have s1 : (1 - s : R) ≠ 0 := ne_of_pos (pos_sub c.s1)
  have e1 : m' * r' = m * r := mul_cancel s1 (by lin [k.2.1])
  have e2 : m * (1 - r) = m' * (1 - r') := mul_cancel s1 (by lin [k.2.2])
  have em : m = m' := by lin
  subst em
  exact ⟨rfl, (mul_cancel (ne_of_pos c.m0) e1).symm, rfl⟩

/-- A complex has finitely many wrong pairs that look like right pairs. -/
theorem clash_list {u : Face → Vec R} (G : Generic K u) (p : Pair) :
    ∃ L : List (Rec R), ∀ ρ, ρ ∈ L ↔ Clash K u p ρ := by
  obtain ⟨M, h⟩ := fibers (A := (Face × Face) × (Face × Face)) (B := R × R × R)
    (fun q t => Clash K u p ⟨q.1.1, q.1.2, q.2.1, q.2.2, t.1, t.2.1, t.2.2⟩)
    (fun q t t' c c' => by
      have k := clash_unique G c c'
      exact Prod.ext k.1 (Prod.ext k.2.1 k.2.2))
    (prod (prod K.faces K.faces) (prod K.faces K.faces))
  refine sublist _ (M.map fun q => ⟨q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2, q.2.1, q.2.2.1, q.2.2.2⟩) ?_
  intro ρ c
  exact List.mem_map.mpr ⟨(((ρ.v, ρ.w), (ρ.a, ρ.b)), (ρ.s, ρ.r, ρ.m)),
    h _ _ (mem_prod (mem_prod c.kv.1 c.kw.1) (mem_prod c.ka.1 c.kb.1)) c, rfl⟩

/-- The mechanism has finitely many arms. -/
theorem spur_list {d : Design R} (G : Generic K d.u) :
    ∃ L : List (Spur R), ∀ S, S ∈ L ↔ S.Ok K d := by
  obtain ⟨A, ha⟩ := clash_list G .p12
  obtain ⟨B, hb⟩ := clash_list G .p23
  refine sublist _ ((prod A K.faces).map (fun q => .top q.1 q.2) ++
    (prod B K.faces).map (fun q => .foot q.1 q.2)) ?_
  intro S h
  cases S with
  | top ρ f =>
    exact List.mem_append_left _
      (List.mem_map.mpr ⟨(ρ, f), mem_prod ((ha ρ).mpr h.1) h.2.1.1, rfl⟩)
  | foot ρ f =>
    exact List.mem_append_right _
      (List.mem_map.mpr ⟨(ρ, f), mem_prod ((hb ρ).mpr h.1) h.2.1.1, rfl⟩)

/-- One depth handles finitely many demands. -/
theorem steep {n : R} (n0 : 0 < n) (L : List (R × R)) (h : ∀ q ∈ L, 0 < q.1) :
    ∃ l : R, 0 ≤ l ∧ ∀ q ∈ L, q.2 < (1 + l * n) * q.1 := by
  obtain ⟨l, l0, hl⟩ := above (L.map fun q => rec' (n * q.1) * q.2)
  refine ⟨l, l0, fun q hq => ?_⟩
  have p := mul_pos n0 (h q hq)
  have e := mul_rec (ne_of_pos p)
  have k := mul_le (le_of_lt p) (hl _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
  lin [h q hq, mulEQ e q.2]

theorem far {n x : R} (h : n ≤ max2 x (0 - x)) : n ≤ x ∨ n ≤ 0 - x := by
  rcases (max2_spec x (0 - x)).2.2 with e | e <;> rw [e] at h
  · exact .inl h
  · exact .inr h

theorem far_pos {x : R} (h : x ≠ 0) : 0 < max2 x (0 - x) := by
  have a := max2_spec x (0 - x)
  refine pos_of_ne (by lin) fun e => h ?_
  rw [e] at a
  lin

/-- **The sizes can be chosen** for every choice of generic directions. -/
theorem exists_sizes {u : Face → Vec R} (G : Generic K u) :
    ∃ d : Design R, d.u = u ∧ Fits K d := by
  obtain ⟨A, hA⟩ := clash_list G .p12
  obtain ⟨B, hB⟩ := clash_list G .p13
  obtain ⟨C, hC⟩ := clash_list G .p23
  have all : ∃ L : Pair → List (Rec R), (∀ p ρ, ρ ∈ L p ↔ Clash K u p ρ) ∧
      L .p12 = A ∧ L .p13 = B ∧ L .p23 = C :=
    ⟨fun | .p12 => A | .p13 => B | .p23 => C, fun p => by cases p <;> assumption, rfl, rfl, rfl⟩
  obtain ⟨L, hL, rfl, rfl, rfl⟩ := all
  -- the width of the cuts
  let near (p : Pair) : List R := (L p).map (fun ρ => ρ.r) ++ (L p).map (fun ρ => 1 - ρ.r) ++
    (prod (L p) (L p)).map fun q => max2 (q.1.s - q.2.r) (0 - (q.1.s - q.2.r))
  let cross (q : Rec R × Rec R × Rec R) : R :=
    (1 - q.2.2.r) * (q.2.1.s * (1 - q.1.s)) - q.2.2.r * (q.1.s * (1 - q.2.1.s))
  let meet : List R := (prod (L .p12) (prod (L .p13) (L .p23))).map fun q =>
    max2 (cross q) (0 - cross q)
  have nearpos : ∀ p, ∀ x ∈ near p, 0 < x := by
    intro p x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
        exact ((hL p ρ).mp hρ).r0
      · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hx
        exact pos_sub ((hL p ρ).mp hρ).r1
    · obtain ⟨⟨ρ, ρ'⟩, hρ, rfl⟩ := List.mem_map.mp hx
      obtain ⟨a, ha, hb⟩ := List.mem_bind.mp hρ
      obtain ⟨b, hb, e⟩ := List.mem_map.mp hb
      cases e
      refine far_pos fun e => G.apart p ρ ρ' ((hL p ρ).mp ha) ((hL p ρ').mp hb) ?_
      have e : ρ.s - ρ'.r = 0 := e
      lin
  have meetpos : ∀ x ∈ meet, 0 < x := by
    intro x hx
    obtain ⟨⟨ρ, ρ', ρ''⟩, hρ, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a, ha, hb⟩ := List.mem_bind.mp hρ
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hb
    cases e
    obtain ⟨a, hb, hc⟩ := List.mem_bind.mp hb
    obtain ⟨b, hc, e⟩ := List.mem_map.mp hc
    cases e
    refine far_pos fun e => G.free ρ ρ' ρ'' ((hL _ ρ).mp ha) ((hL _ ρ').mp hb) ((hL _ ρ'').mp hc) ?_
    have e : (1 - ρ''.r) * (ρ'.s * (1 - ρ.s)) - ρ''.r * (ρ.s * (1 - ρ'.s)) = 0 := e
    lin
  obtain ⟨m, m0, hm⟩ := below (1 :: (near .p12 ++ near .p13 ++ near .p23 ++ meet)) (by
    intro x hx
    rcases List.mem_cons.mp hx with e | hx
    · rw [e]; exact one_pos
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact nearpos _ x hx
        · exact nearpos _ x hx
      · exact nearpos _ x hx
    · exact meetpos x hx)
  have hm1 : m ≤ 1 := hm 1 (List.mem_cons_self _ _)
  have hmn : ∀ p, ∀ x ∈ near p, m ≤ x := by
    intro p x hx
    refine hm x (List.mem_cons_of_mem _ ?_)
    cases p <;> simp only [List.mem_append] <;> simp only [hx, true_or, or_true]
  have hmm : ∀ x ∈ meet, m ≤ x := by
    intro x hx
    refine hm x (List.mem_cons_of_mem _ ?_)
    simp only [List.mem_append, hx, or_true]
  have he := half_eq (R := R)
  have h0 := rec_pos (two_pos (R := R))
  have hn0 : 0 < half * (half * m) := mul_pos h0 (mul_pos h0 m0)
  have hn4 : 4 * (half * (half * m)) = m := by
    lin [mulEQ he m, mulEQ he (half * m)]
  generalize half * (half * m) = n at *
  have nm : n ≤ m := by lin
  -- the depth for vertex and edge
  obtain ⟨l1, l10, hl1⟩ := steep hn0 ((L .p12).map fun ρ => (ρ.m, 1)) (by
    intro q hq
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hq
    exact ((hL _ ρ).mp hρ).m0)
  -- the height in the middle
  obtain ⟨h, hh0, hh⟩ := above ((L .p12).map fun ρ =>
    rec' (n * (ρ.s * (1 - ρ.s))) * ((1 + l1 * n) * ρ.m))
  -- the depth for vertex and triangle
  obtain ⟨l2, l20, hl2⟩ := steep hn0 ((L .p13).map (fun ρ => (ρ.m, 1)) ++
    (prod (L .p12) (L .p13)).map fun q => (q.2.m * q.1.s, 1 + h)) (by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hq
      exact ((hL _ ρ).mp hρ).m0
    · obtain ⟨⟨ρ, ρ'⟩, hρ, rfl⟩ := List.mem_map.mp hq
      obtain ⟨a, ha, hb⟩ := List.mem_bind.mp hρ
      obtain ⟨b, hb, e⟩ := List.mem_map.mp hb
      cases e
      exact mul_pos ((hL _ ρ').mp hb).m0 ((hL _ ρ).mp ha).s0)
  -- the depth for edge and triangle
  obtain ⟨l3, l30, hl3⟩ := steep hn0 ((L .p23).map (fun ρ => (ρ.m, 1)) ++
    (prod (L .p12 ++ L .p13) (L .p23)).map (fun q => (q.2.m * (1 - q.1.s), 1 + n * l1 + n * l2 + h)) ++
    (L .p23).map (fun ρ => (ρ.m * n, 1 + n * l1 + n * l2 + h))) (by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hq
        exact ((hL _ ρ).mp hρ).m0
      · obtain ⟨⟨ρ, ρ'⟩, hρ, rfl⟩ := List.mem_map.mp hq
        obtain ⟨a, ha, hb⟩ := List.mem_bind.mp hρ
        obtain ⟨b, hb, e⟩ := List.mem_map.mp hb
        cases e
        refine mul_pos ((hL _ ρ').mp hb).m0 (pos_sub ?_)
        rcases List.mem_append.mp ha with ha | ha
        · exact ((hL _ ρ).mp ha).s1
        · exact ((hL _ ρ).mp ha).s1
    · obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hq
      exact mul_pos ((hL _ ρ).mp hρ).m0 hn0)
  refine ⟨⟨u, fun p => (L p).map fun ρ => ρ.r, n, fun | .p12 => l1 | .p13 => l2 | .p23 => l3, h⟩,
    rfl, ?_⟩
  refine ⟨G, ?_, hn0, by show 4 * n ≤ 1; lin, ?_, hh0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p r
    show r ∈ (L p).map _ ↔ _
    rw [List.mem_map]
    exact ⟨fun ⟨ρ, a, b⟩ => ⟨ρ, (hL p ρ).mp a, b⟩, fun ⟨ρ, a, b⟩ => ⟨ρ, (hL p ρ).mpr a, b⟩⟩
  · intro p; cases p <;> assumption
  · intro p ρ c
    have c := (hL p ρ).mpr c
    show 4 * n ≤ _ ∧ 4 * n ≤ _
    rw [hn4]
    exact ⟨hmn p _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨ρ, c, rfl⟩))),
      hmn p _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨ρ, c, rfl⟩)))⟩
  · intro p ρ ρ' c c'
    have k := hmn p _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨(ρ, ρ'), mem_prod ((hL p ρ).mpr c) ((hL p ρ').mpr c'), rfl⟩))
    show n ≤ _ ∨ n ≤ _
    rcases far (le_trans nm k) with g | g
    · exact .inl g
    · right
      have g : n ≤ 0 - (ρ.s - ρ'.r) := g
      lin
  · intro ρ ρ' ρ'' c c' c''
    have k := hmm _ (List.mem_map.mpr ⟨(ρ, ρ', ρ''), mem_prod ((hL _ ρ).mpr c)
      (mem_prod ((hL _ ρ').mpr c') ((hL _ ρ'').mpr c'')), rfl⟩)
    show n ≤ _ ∨ n ≤ _
    rcases far (le_trans nm k) with g | g
    · exact .inl g
    · right
      have g : n ≤ 0 - ((1 - ρ''.r) * (ρ'.s * (1 - ρ.s)) - ρ''.r * (ρ.s * (1 - ρ'.s))) := g
      lin
  · intro p ρ c
    have c := (hL p ρ).mpr c
    cases p with
    | p12 => exact hl1 _ (List.mem_map.mpr ⟨ρ, c, rfl⟩)
    | p13 => exact hl2 _ (List.mem_append_left _ (List.mem_map.mpr ⟨ρ, c, rfl⟩))
    | p23 => exact hl3 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨ρ, c, rfl⟩)))
  · intro ρ c
    have k := hh _ (List.mem_map.mpr ⟨ρ, (hL _ ρ).mpr c, rfl⟩)
    have p := mul_pos hn0 (mul_pos c.s0 (pos_sub c.s1))
    have e := mul_rec (ne_of_pos p)
    have q := mul_le (le_of_lt p) k
    show (1 + l1 * n) * ρ.m ≤ h * (n * (ρ.s * (1 - ρ.s)))
    lin [mulEQ e ((1 + l1 * n) * ρ.m)]
  · intro ρ ρ' c c'
    have k := hl2 _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨(ρ, ρ'), mem_prod ((hL _ ρ).mpr c) ((hL _ ρ').mpr c'), rfl⟩))
    have k : 1 + h < (1 + l2 * n) * (ρ'.m * ρ.s) := k
    show 1 + h < (1 + l2 * n) * ρ'.m * ρ.s
    lin
  · intro ρ ρ' c c'
    have k := hl3 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨(ρ, ρ'), mem_prod (List.mem_append_left _ ((hL _ ρ).mpr c)) ((hL _ ρ').mpr c'), rfl⟩)))
    have k : 1 + n * l1 + n * l2 + h < (1 + l3 * n) * (ρ'.m * (1 - ρ.s)) := k
    show 1 + n * l1 + n * l2 + h < (1 + l3 * n) * ρ'.m * (1 - ρ.s)
    lin
  · intro ρ ρ' c c'
    have k := hl3 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨(ρ, ρ'), mem_prod (List.mem_append_right _ ((hL _ ρ).mpr c)) ((hL _ ρ').mpr c'), rfl⟩)))
    have k : 1 + n * l1 + n * l2 + h < (1 + l3 * n) * (ρ'.m * (1 - ρ.s)) := k
    show 1 + n * l1 + n * l2 + h < (1 + l3 * n) * ρ'.m * (1 - ρ.s)
    lin
  · intro ρ c
    have k := hl3 _ (List.mem_append_right _ (List.mem_map.mpr ⟨ρ, (hL _ ρ).mpr c, rfl⟩))
    have k : 1 + n * l1 + n * l2 + h < (1 + l3 * n) * (ρ.m * n) := k
    show 1 + n * l1 + n * l2 + h < (1 + l3 * n) * ρ.m * n
    lin

end Finite
end FourMovers

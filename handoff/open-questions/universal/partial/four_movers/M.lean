-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
-- PARTIAL, a fragment to be placed inside FourMovers.lean. See the README.md of this handoff folder.

/-! ### Every walk is a play -/

section Cuts

/-- An interval is cut into finitely many pieces on each of which `P` holds. -/
inductive Cut (P : R → R → Prop) : R → R → Prop
  | one {a b} : a ≤ b → P a b → Cut P a b
  | two {a b c} : Cut P a b → Cut P b c → Cut P a c

/-- The statement passes to smaller intervals. -/
def Down (P : R → R → Prop) : Prop := ∀ a b a' b', P a b → a ≤ a' → a' ≤ b' → b' ≤ b → P a' b'

theorem Cut.le {P : R → R → Prop} {a b : R} (h : Cut P a b) : a ≤ b := by
  induction h with
  | one h _ => exact h
  | two _ _ h g => exact le_trans h g

theorem Cut.mono {P Q : R → R → Prop} (h : ∀ a b, P a b → Q a b) {a b : R} (c : Cut P a b) : Cut Q a b := by
  induction c with
  | one e p => exact .one e (h _ _ p)
  | two _ _ x y => exact .two x y

theorem Cut.join {P : R → R → Prop} {a b : R} (c : Cut (Cut P) a b) : Cut P a b := by
  induction c with
  | one _ p => exact p
  | two _ _ x y => exact .two x y

theorem Cut.part {P : R → R → Prop} (D : Down P) {a b : R} (c : Cut P a b) :
    ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b → Cut P a' b' := by
  induction c with
  | one _ p => exact fun a' b' h1 h2 h3 => .one h2 (D _ _ _ _ p h1 h2 h3)
  | @two a m b _ _ x y =>
    intro a' b' h1 h2 h3
    rcases Num.le_total' b' m with g | g
    · exact x a' b' h1 h2 g
    · rcases Num.le_total' m a' with k | k
      · exact y a' b' k h2 h3
      · exact .two (x a' m h1 k (le_refl _)) (y m b' (le_refl _) g h3)

theorem Cut.and {P Q : R → R → Prop} (D : Down P) (E : Down Q) {a b : R} (c : Cut P a b)
    (c' : Cut Q a b) : Cut (fun a b => P a b ∧ Q a b) a b := by
  induction c with
  | @one a b _ p =>
    clear E
    revert p
    induction c' with
    | one g q => exact fun p => .one g ⟨p, q⟩
    | @two a m b u v x y =>
      exact fun p => .two (x (D _ _ _ _ p (le_refl _) u.le v.le)) (y (D _ _ _ _ p u.le v.le (le_refl _)))
  | @two a m b u v x y =>
    exact .two (x (c'.part E _ _ (le_refl _) u.le v.le)) (y (c'.part E _ _ u.le v.le (le_refl _)))

def Aff (g : R → R) (a b : R) : Prop := ∃ A B : R, ∀ t, a ≤ t → t ≤ b → g t = A + t * B

theorem aff_down (g : R → R) : Down (Aff g) := fun _ _ _ _ ⟨A, B, h⟩ h1 _ h3 =>
  ⟨A, B, fun t t0 t1 => h t (le_trans h1 t0) (le_trans t1 h3)⟩

def Sign (g : R → R) (a b : R) : Prop :=
  (∀ t, a ≤ t → t ≤ b → 0 ≤ g t) ∨ ∀ t, a ≤ t → t ≤ b → g t ≤ 0

theorem between {A B a b t : R} (h0 : a ≤ t) (h1 : t ≤ b) :
    (0 ≤ A + a * B → 0 ≤ A + b * B → 0 ≤ A + t * B) ∧
    (A + a * B ≤ 0 → A + b * B ≤ 0 → A + t * B ≤ 0) := by
  rcases Num.le_total' 0 B with g | g
  · have := mulLE h0 g
    have := mulLE h1 g
    exact ⟨fun _ _ => by lin, fun _ _ => by lin⟩
  · have := mulLE h0 g
    have := mulLE h1 g
    exact ⟨fun _ _ => by lin, fun _ _ => by lin⟩

theorem aff_sign {g : R → R} {a b : R} (ab : a ≤ b) (h : Aff g a b) : Cut (Sign g) a b := by
  obtain ⟨A, B, h⟩ := h
  have all : ∀ {a' b'}, a ≤ a' → a' ≤ b' → b' ≤ b →
      ((0 ≤ A + a' * B ∧ 0 ≤ A + b' * B) ∨ (A + a' * B ≤ 0 ∧ A + b' * B ≤ 0)) → Cut (Sign g) a' b' := by
    intro a' b' h1 h2 h3 k
    refine .one h2 ?_
    rcases k with ⟨k, l⟩ | ⟨k, l⟩
    · left
      intro t t0 t1
      rw [h t (le_trans h1 t0) (le_trans t1 h3)]
      exact (between t0 t1).1 k l
    · right
      intro t t0 t1
      rw [h t (le_trans h1 t0) (le_trans t1 h3)]
      exact (between t0 t1).2 k l
  rcases Classical.em (B = 0) with z | z
  · refine all (le_refl _) ab (le_refl _) ?_
    rw [z, mul_zero, mul_zero]
    rcases Num.le_total' 0 (A + 0) with k | k
    · exact .inl ⟨k, k⟩
    · exact .inr ⟨k, k⟩
  · have e := mul_rec z
    have root : A + (0 - A) * rec' B * B = 0 := by lin [mulEQ e A]
    generalize (0 - A) * rec' B = r at root
    rcases Num.le_total' 0 (A + a * B) with k | k <;> rcases Num.le_total' 0 (A + b * B) with l | l
    · exact all (le_refl _) ab (le_refl _) (.inl ⟨k, l⟩)
    · rcases Num.le_total' a r with g | g
      · rcases Num.le_total' r b with g' | g'
        · exact .two (all (le_refl _) g g' (.inl ⟨k, le_of_eq root.symm⟩))
            (all g g' (le_refl _) (.inr ⟨le_of_eq root, l⟩))
        · exact all (le_refl _) ab (le_refl _) (.inl ⟨k, (between ab g').1 k (le_of_eq root.symm)⟩)
      · exact all (le_refl _) ab (le_refl _) (.inr ⟨(between g ab).2 (le_of_eq root) l, l⟩)
    · rcases Num.le_total' a r with g | g
      · rcases Num.le_total' r b with g' | g'
        · exact .two (all (le_refl _) g g' (.inr ⟨k, le_of_eq root⟩))
            (all g g' (le_refl _) (.inl ⟨le_of_eq root.symm, l⟩))
        · exact all (le_refl _) ab (le_refl _) (.inr ⟨k, (between ab g').2 k (le_of_eq root)⟩)
      · exact all (le_refl _) ab (le_refl _) (.inl ⟨(between g ab).1 (le_of_eq root.symm) l, l⟩)
    · exact all (le_refl _) ab (le_refl _) (.inr ⟨k, l⟩)

/-- The function is made of finitely many straight pieces. -/
def Bent (g : R → R) (a b : R) : Prop := Cut (Aff g) a b

theorem Bent.lin {a b : R} (h : a ≤ b) (A B : R) : Bent (fun t => A + t * B) a b :=
  .one h ⟨A, B, fun _ _ _ => rfl⟩

theorem Bent.add {f g : R → R} {a b : R} (h : Bent f a b) (k : Bent g a b) :
    Bent (fun t => f t + g t) a b :=
  (Cut.and (aff_down f) (aff_down g) h k).mono fun a b ⟨⟨A, B, h⟩, ⟨C, D, k⟩⟩ =>
    ⟨A + C, B + D, fun t t0 t1 => by
      show f t + g t = _
      rw [h t t0 t1, k t t0 t1]; ring⟩

theorem Bent.scale {f : R → R} {a b : R} (c : R) (h : Bent f a b) : Bent (fun t => c * f t) a b :=
  h.mono fun a b ⟨A, B, h⟩ => ⟨c * A, c * B, fun t t0 t1 => by
    show c * f t = _
    rw [h t t0 t1]; ring⟩

theorem bent_choice {f g k : R → R} {a b : R} (h : Bent f a b) (h' : Bent g a b)
    (c : ∀ t, f t ≤ g t → k t = f t) (c' : ∀ t, g t ≤ f t → k t = g t) : Bent k a b := by
  refine Cut.join ?_
  have both := Cut.and (aff_down f) (aff_down g) h h'
  clear h h'
  induction both with
  | @one a b ab p =>
    refine .one ab ?_
    obtain ⟨⟨A, B, h⟩, ⟨C, D, l⟩⟩ := p
    have s := aff_sign (g := fun t => f t - g t) ab ⟨A - C, B - D, fun t t0 t1 => by
      show f t - g t = _
      rw [h t t0 t1, l t t0 t1]; ring⟩
    have inside : ∀ {a' b'}, Cut (Sign fun t => f t - g t) a' b' → a ≤ a' → b' ≤ b → Cut (Aff k) a' b' := by
      intro a' b' s
      induction s with
      | one e q =>
        intro h1 h2
        refine .one e ?_
        rcases q with q | q
        · exact ⟨C, D, fun t t0 t1 => by
            have q := q t t0 t1
            have q : 0 ≤ f t - g t := q
            rw [c' t (by lin), l t (le_trans h1 t0) (le_trans t1 h2)]⟩
        · exact ⟨A, B, fun t t0 t1 => by
            have q := q t t0 t1
            have q : f t - g t ≤ 0 := q
            rw [c t (by lin), h t (le_trans h1 t0) (le_trans t1 h2)]⟩
      | two u v x y => exact fun h1 h2 => .two (x h1 (le_trans v.le h2)) (y (le_trans h1 u.le) h2)
    exact inside s (le_refl _) (le_refl _)
  | two _ _ x y => exact .two x y

theorem min2_left {a b : R} (h : a ≤ b) : min2 a b = a := if_pos h
theorem min2_right {a b : R} (h : b ≤ a) : min2 a b = b := by
  have s := min2_spec a b
  refine Num.le_antisymm' _ _ s.2.1 ?_
  rcases s.2.2 with e | e <;> rw [e]
  · exact h
  · exact le_refl _
theorem max2_right {a b : R} (h : a ≤ b) : max2 a b = b := if_pos h
theorem max2_left {a b : R} (h : b ≤ a) : max2 a b = a := by
  have s := max2_spec a b
  refine Num.le_antisymm' _ _ ?_ s.1
  rcases s.2.2 with e | e <;> rw [e]
  · exact le_refl _
  · exact h

theorem Bent.min2 {f g : R → R} {a b : R} (h : Bent f a b) (k : Bent g a b) :
    Bent (fun t => min2 (f t) (g t)) a b :=
  bent_choice h k (fun _ => min2_left) (fun _ => min2_right)

theorem Bent.max2 {f g : R → R} {a b : R} (h : Bent f a b) (k : Bent g a b) :
    Bent (fun t => max2 (f t) (g t)) a b :=
  bent_choice k h (fun _ => max2_left) (fun _ => max2_right)

theorem Bent.congr {f g : R → R} {a b : R} (h : Bent f a b) (e : ∀ t, g t = f t) : Bent g a b := by
  rw [show g = f from funext e]; exact h

theorem bent_bump (n : R) {f g : R → R} {a b : R} (h : Bent f a b) (k : Bent g a b) (ab : a ≤ b) :
    ∀ rs, Bent (fun t => bump n rs (f t) (g t)) a b
  | [] => (Bent.lin ab 0 0).congr fun t => by
    show (0 : R) = 0 + t * 0
    ring
  | r :: rs => by
    have s := (h.add k).scale n
    have u := (h.scale (1 - r)).add (k.scale (-r))
    have v := (h.scale (-(1 - r))).add (k.scale r)
    exact (bent_bump n h k ab rs).max2 (((s.add u).congr fun t => by
      show n * (f t + g t) + ((1 - r) * f t - r * g t) = _
      ring).min2 ((s.add v).congr fun t => by
      show n * (f t + g t) - ((1 - r) * f t - r * g t) = _
      ring))

/-- Along a straight line of masses the height has finitely many straight pieces. -/
theorem bent_height (d : Design R) (m m' : Vec R) : Bent (fun t => d.height (blend m m' t)) 0 1 := by
  have z : (0 : R) ≤ 1 := zero_le_one
  have c : ∀ x y : R, Bent (fun t => (1 - t) * x + t * y) 0 1 := fun x y =>
    (Bent.lin z x (y - x)).congr fun t => by ring
  have X := c m.x m'.x
  have Y := c m.y m'.y
  have Z := c m.z m'.z
  exact (((((X.add Y).add Z).add ((bent_bump d.n X Y z (d.cut .p12)).scale (d.l .p12))).add
    ((bent_bump d.n X Z z (d.cut .p13)).scale (d.l .p13))).add
    ((bent_bump d.n Y Z z (d.cut .p23)).scale (d.l .p23))).add
    ((X.min2 (Y.min2 Z)).scale d.h)

end Cuts

section Back
variable {K : Complex} {d : Design R}

/-- The masses `m` and `m'` lie in the simplex with the corners `a, b, c`. -/
structure Span (K : Complex) (m m' : Vec R) (a b c : Face) : Prop where
  s0 : Simplex m
  s1 : Simplex m'
  la : 0 < m.x ∨ 0 < m'.x → Kind K 1 a
  lb : 0 < m.y ∨ 0 < m'.y → Kind K 2 b
  lc : 0 < m.z ∨ 0 < m'.z → Kind K 3 c
  ab : 0 < m.x ∨ 0 < m'.x → 0 < m.y ∨ 0 < m'.y → a ⊆ b
  ac : 0 < m.x ∨ 0 < m'.x → 0 < m.z ∨ 0 < m'.z → a ⊆ c
  bc : 0 < m.y ∨ 0 < m'.y → 0 < m.z ∨ 0 < m'.z → b ⊆ c

theorem span_in {m m' : Vec R} {a b c : Face} (S : Span K m m' a b c) {t : R} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    InComplex K ⟨blend m m' t, a, b, c⟩ := by
  have t1' : 0 ≤ 1 - t := sub_nonneg t1
  have back : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → 0 < (1 - t) * x + t * y → 0 < x ∨ 0 < y := by
    intro x y hx hy h
    rcases eq_or_pos hx with z | z
    · rcases eq_or_pos hy with w | w
      · rw [z, w] at h
        exact absurd (by ring) (ne_of_pos h)
      · exact .inr w
    · exact .inl z
  obtain ⟨⟨x0, y0, z0, s⟩, ⟨x1, y1, z1, s'⟩, la, lb, lc, ab, ac, bc⟩ := S
  have nn : ∀ {x y : R}, 0 ≤ x → 0 ≤ y → 0 ≤ (1 - t) * x + t * y := fun hx hy => by
    lin [mul_nonneg t1' hx, mul_nonneg t0 hy]
  refine ⟨⟨nn x0 x1, nn y0 y1, nn z0 z1, ?_⟩,
    ⟨fun h => la (back x0 x1 h), fun h => lb (back y0 y1 h), fun h => lc (back z0 z1 h)⟩,
    fun h g => ab (back x0 x1 h) (back y0 y1 g), fun h g => ac (back x0 x1 h) (back z0 z1 g),
    fun h g => bc (back y0 y1 h) (back z0 z1 g)⟩
  show (1 - t) * m.x + t * m'.x + ((1 - t) * m.y + t * m'.y) + ((1 - t) * m.z + t * m'.z) = 1
  lin [mulEQ s (1 - t), mulEQ s' t]

/-- Where the height is straight, the straight way between two poses passes all tests. -/
theorem span_straight (F : Fits K d) {m m' : Vec R} {a b c : Face} (S : Span K m m' a b c) {s t : R}
    (s0 : 0 ≤ s) (st : s ≤ t) (t1 : t ≤ 1) (h : Aff (fun t => d.height (blend m m' t)) s t) :
    Straight K d (place d ⟨blend m m' s, a, b, c⟩) (place d ⟨blend m m' t, a, b, c⟩) := by
  obtain ⟨A, B, h⟩ := h
  intro r r0 r1
  have hs := h s (le_refl _) st
  have ht := h t st (le_refl _)
  simp only at hs ht
  have Hs := height_pos F (span_in S s0 (le_trans st t1)).1
  have Ht := height_pos F (span_in S (le_trans s0 st) t1).1
  simp only at Hs Ht
  have es := mul_rec (ne_of_pos Hs)
  have et := mul_rec (ne_of_pos Ht)
  have ks := rec_pos Hs
  have kt := rec_pos Ht
  have r1' : 0 ≤ 1 - r := sub_nonneg r1
  unfold place
  simp only
  rw [line_pose]
  generalize rec' (d.height (blend m m' s)) = κ at *
  generalize rec' (d.height (blend m m' t)) = μ at *
  have D0 : 0 < (1 - r) * κ + r * μ := by
    rcases eq_or_pos r0 with z | z
    · rw [z]; lin
    · lin [mul_pos z kt, mul_nonneg r1' (le_of_lt ks)]
  have De := mul_rec (ne_of_pos D0)
  have Dp := rec_pos D0
  generalize hD : (1 - r) * κ + r * μ = D at *
  generalize rec' D = E at *
  -- the place on the line of masses
  let v := s + E * (r * μ) * (t - s)
  have w0 : 0 ≤ E * (r * μ) := mul_nonneg (le_of_lt Dp) (mul_nonneg r0 (le_of_lt kt))
  have w1 : E * (r * μ) ≤ 1 := by
    have := mul_nonneg (le_of_lt Dp) (mul_nonneg r1' (le_of_lt ks))
    lin [mulEQ hD E]
  have v0 : s ≤ v := by
    have := mul_nonneg w0 (sub_nonneg st)
    show s ≤ s + E * (r * μ) * (t - s)
    lin
  have v1 : v ≤ t := by
    have := mulLE w1 st
    show s + E * (r * μ) * (t - s) ≤ t
    lin
  have Dv : D * v = (1 - r) * κ * s + r * μ * t := by
    show D * (s + E * (r * μ) * (t - s)) = _
    lin [mulEQ De (r * μ * (t - s)), mulEQ hD s]
  have hv : d.height (blend m m' v) * D = 1 := by
    have := h v v0 v1
    simp only at this
    rw [this]
    rw [hs] at es
    rw [ht] at et
    lin [mulEQ Dv B, mulEQ es (1 - r), mulEQ et r, mulEQ hD A]
  have Hv := height_pos F (span_in S (le_trans s0 v0) (le_trans v1 t1)).1
  simp only at Hv
  have kv : rec' (d.height (blend m m' v)) = D := mul_cancel (ne_of_pos Hv) (by rw [hv, mul_rec (ne_of_pos Hv)])
  have goal : pose d (blend (κ * blend m m' s) (μ * blend m m' t) r) a b c =
      place d ⟨blend m m' v, a, b, c⟩ := by
    unfold place
    simp only
    rw [kv]
    congr 1
    unfold blend
    ext <;> simp only [mul_x, mul_y, mul_z]
    · lin [mulEQ Dv (m'.x - m.x), mulEQ hD m.x]
    · lin [mulEQ Dv (m'.y - m.y), mulEQ hD m.y]
    · lin [mulEQ Dv (m'.z - m.z), mulEQ hD m.z]
  rw [goal]
  exact (solution_set F _).mpr (.inl ⟨_, span_in S (le_trans s0 v0) (le_trans v1 t1), rfl⟩)

theorem reading_place (F : Fits K d) {q : Pt R} (h : InComplex K q) : Same (reading K d (place d q)) q :=
  reads_unique F (reading_spec F ((solution_set F _).mpr (.inl ⟨q, h, rfl⟩))) ⟨h, .inl rfl⟩

theorem change_eq {f f' g : Face} {s t : R} (h0 : 0 ≤ s) (h1 : 0 ≤ t) (hf : 0 < s → f = g)
    (hf' : 0 < t → f' = g) : change f f' s t = dist s t := by
  unfold change
  split
  · rfl
  · next ne =>
    unfold dist
    rcases eq_or_pos h0 with z | z
    · rw [max2_right (by lin)]; lin
    · rcases eq_or_pos h1 with w | w
      · rw [max2_left (by lin)]; lin
      · exact absurd ((hf z).trans (hf' w).symm) ne

theorem away_span {q q' : Pt R} {m m' : Vec R} {a b c : Face} (h : Same q ⟨m, a, b, c⟩)
    (h' : Same q' ⟨m', a, b, c⟩) (s : Simplex m) (s' : Simplex m') :
    away q q' = half * (dist m.x m'.x + dist m.y m'.y + dist m.z m'.z) := by
  obtain ⟨e, ea, eb, ec⟩ := h
  obtain ⟨e', ea', eb', ec'⟩ := h'
  simp only at e e' ea eb ec ea' eb' ec'
  unfold away
  rw [e] at ea eb ec ⊢
  rw [e'] at ea' eb' ec' ⊢
  rw [change_eq s.1 s'.1 ea ea', change_eq s.2.1 s'.2.1 eb eb', change_eq s.2.2.1 s'.2.2.1 ec ec']

theorem dist_blend {x y s t : R} (st : s ≤ t) :
    dist ((1 - s) * x + s * y) ((1 - t) * x + t * y) = (t - s) * dist x y := by
  unfold dist
  rw [← max2_scale (sub_nonneg st)]
  congr 1 <;> ring

/-! Two plays one after the other. -/

theorem final_append {A : Type} : ∀ (l : List A) (a : A) (m : List A), final a (l ++ m) = final (final a l) m
  | [], _, _ => rfl
  | b :: l, _, m => final_append l b m

theorem play_append : ∀ (ps : List (Pose R)) {p : Pose R} {qs}, Play K d p ps → Play K d (final p ps) qs →
    Play K d p (ps ++ qs)
  | [], _, _, _, h => h
  | _ :: ps, _, _, ⟨g, gs⟩, h => ⟨g, play_append ps gs h⟩

theorem travel_append : ∀ (ps : List (Pose R)) (p : Pose R) (qs), travel K d p (ps ++ qs) =
    travel K d p ps + travel K d (final p ps) qs
  | [], _, _ => (zero_add _).symm
  | q :: ps, p, qs => by
    show away _ _ + travel K d q (ps ++ qs) = away _ _ + travel K d q ps + travel K d (final q ps) qs
    rw [travel_append ps q qs, Num.add_assoc']

theorem follow_append : ∀ (ps : List (Pose R)) {p qs f fs gs}, Follow K d p ps f fs →
    Follow K d (final p ps) qs (final f fs) gs → Follow K d p (ps ++ qs) f (fs ++ gs)
  | [], _, _, _, [], _, _, h => h
  | [], _, _, _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, _, _, [], _, h, _ => h.elim
  | _ :: ps, _, _, _, _ :: _, _, ⟨a, h⟩, g => ⟨a, follow_append ps h g⟩

theorem at_same {q q' : Pt R} (h : Same q q') {f : Face} (a : At q' f) : At q f := by
  obtain ⟨e, ea, eb, ec⟩ := h
  rcases a with ⟨x, r⟩ | ⟨x, r⟩ | ⟨x, r⟩ <;> rw [← e] at x
  · exact .inl ⟨x, r.trans (ea x).symm⟩
  · exact .inr (.inl ⟨x, r.trans (eb x).symm⟩)
  · exact .inr (.inr ⟨x, r.trans (ec x).symm⟩)

/-- A segment inside a simplex is played in finitely many straight pieces. Its travel is its length. -/
theorem span_play (F : Fits K d) {m m' : Vec R} {a b c : Face} (S : Span K m m' a b c) (χ : R → Face)
    (hχ : ∀ t, 0 ≤ t → t ≤ 1 → At ⟨blend m m' t, a, b, c⟩ (χ t)) (near : ∀ s t, Near (χ s) (χ t))
    {s t : R} (h : Bent (fun t => d.height (blend m m' t)) s t) : 0 ≤ s → t ≤ 1 →
    ∃ ps fs, Play K d (place d ⟨blend m m' s, a, b, c⟩) ps ∧
      final (place d ⟨blend m m' s, a, b, c⟩) ps = place d ⟨blend m m' t, a, b, c⟩ ∧
      travel K d (place d ⟨blend m m' s, a, b, c⟩) ps =
        (t - s) * (half * (dist m.x m'.x + dist m.y m'.y + dist m.z m'.z)) ∧
      Follow K d (place d ⟨blend m m' s, a, b, c⟩) ps (χ s) fs ∧ final (χ s) fs = χ t ∧
      Alike (χ s :: fs) [χ s, χ t] := by
  induction h with
  | @one s t st h =>
    intro s0 t1
    have is := span_in S s0 (le_trans st t1)
    have it := span_in S (le_trans s0 st) t1
    have rs := reading_place F is
    have rt := reading_place F it
    refine ⟨[place d ⟨blend m m' t, a, b, c⟩], [χ t], ⟨span_straight F S s0 st t1 h,
      (solution_set F _).mpr (.inl ⟨_, it, rfl⟩)⟩, rfl, ?_,
      ⟨at_same rs (hχ s s0 (le_trans st t1)), at_same rt (hχ t (le_trans s0 st) t1)⟩, rfl, .refl _⟩
    show away _ _ + 0 = _
    rw [away_span rs rt is.1 it.1, add_zero]
    unfold blend
    simp only
    rw [dist_blend st, dist_blend st, dist_blend st]
    ring
  | @two s r t h1 h2 x y =>
    intro s0 t1
    obtain ⟨ps, fs, p1, p2, p3, p4, p5, p6⟩ := x s0 (le_trans h2.le t1)
    obtain ⟨qs, gs, q1, q2, q3, q4, q5, q6⟩ := y (le_trans s0 h1.le) t1
    refine ⟨ps ++ qs, fs ++ gs, play_append ps p1 (p2 ▸ q1), ?_, ?_, follow_append ps p4 ?_, ?_, ?_⟩
    · rw [final_append, p2, q2]
    · rw [travel_append, p2, p3, q3]; ring
    · rw [p2, p5]; exact q4
    · rw [final_append, p5, q5]
    · have e1 : Alike (χ s :: (fs ++ gs)) ([χ s, χ r] ++ gs) := p6.append gs
      have e2 : Alike ([χ s, χ r] ++ gs) [χ s, χ r, χ t] := q6.cons (χ s)
      exact e1.trans (e2.trans (.cut [] _ _ _ [] (near _ _) (near _ _) (near _ _)))

/-- For increasing lists containment is the same as being a sublist. -/
theorem sub_list : ∀ (g f : List Nat), g.Pairwise (· < ·) → f.Pairwise (· < ·) → f ⊆ g → f.Sublist g
  | g, [], _, _, _ => List.nil_sublist g
  | [], x :: f, _, _, h => absurd (h (List.mem_cons_self x f)) (List.not_mem_nil _)
  | y :: g, x :: f, hg, hf, h => by
    have hg' := List.pairwise_cons.mp hg
    have hf' := List.pairwise_cons.mp hf
    rcases List.mem_cons.mp (h (List.mem_cons_self x f)) with e | e
    · subst e
      refine (sub_list g f hg'.2 hf'.2 fun z hz => ?_).cons₂ x
      rcases List.mem_cons.mp (h (List.mem_cons_of_mem _ hz)) with k | k
      · exact absurd (hf'.1 z hz) (by omega)
      · exact k
    · refine (sub_list g (x :: f) hg'.2 hf fun z hz => ?_).cons y
      have xy := hg'.1 x e
      rcases List.mem_cons.mp (h hz) with k | k
      · rcases List.mem_cons.mp hz with l | l
        · omega
        · have := hf'.1 z l
          omega
      · exact k

theorem near_cases {f g : Face} (hf : f ∈ K.faces) (hg : g ∈ K.faces) (n : Near f g) (ne : f ≠ g) :
    (f ⊆ g ∧ f.length < g.length) ∨ (g ⊆ f ∧ g.length < f.length) := by
  have key : ∀ {f g : Face}, f ∈ K.faces → g ∈ K.faces → f ≠ g → f ⊆ g → f.length < g.length := by
    intro f g hf hg ne h
    have s := sub_list g f (K.sorted g hg) (K.sorted f hf) h
    refine Nat.lt_of_le_of_ne s.length_le fun e => ne (s.eq_of_length e)
  exact n.imp (fun h => ⟨h, key hf hg ne h⟩) (fun h => ⟨h, key hg hf (Ne.symm ne) h⟩)

/-- **An edge is a play of travel one.** -/
theorem edge_play (F : Fits K d) {f g : Face} (hf : f ∈ K.faces) (hg : g ∈ K.faces) (n : Near f g)
    (ne : f ≠ g) : ∃ ps fs, Play K d (place d (corner f)) ps ∧
      final (place d (corner f)) ps = place d (corner g) ∧ travel K d (place d (corner f)) ps = 1 ∧
      Follow K d (place d (corner f)) ps f fs ∧ final f fs = g ∧ Alike (f :: fs) [f, g] := by
  have o := one_pos (R := R)
  have z := lt_irrefl (0 : R)
  have he := half_eq (R := R)
  have cf := corner_in (R := R) hf
  have cg := corner_in (R := R) hg
  -- the general step, once the three faces are named
  have main : ∀ a b c : Face, Same (corner (R := R) f) ⟨(corner f).m, a, b, c⟩ →
      Same (corner (R := R) g) ⟨(corner g).m, a, b, c⟩ →
      Span K (corner (R := R) f).m (corner g).m a b c →
      dist (corner (R := R) f).m.x (corner g).m.x + dist (corner f).m.y (corner g).m.y +
        dist (corner f).m.z (corner g).m.z = 2 →
      (∀ t : R, 0 ≤ t → t ≤ 1 → (0 < t → At ⟨blend (corner f).m (corner g).m t, a, b, c⟩ g) ∧
        (¬ 0 < t → At ⟨blend (corner f).m (corner g).m t, a, b, c⟩ f)) →
      ∃ ps fs, Play K d (place d (corner f)) ps ∧
      final (place d (corner f)) ps = place d (corner g) ∧ travel K d (place d (corner f)) ps = 1 ∧
      Follow K d (place d (corner f)) ps f fs ∧ final f fs = g ∧ Alike (f :: fs) [f, g] := by
    intro a b c sf sg S two at'
    open Classical in
    let χ : R → Face := fun t => if 0 < t then g else f
    have χ1 : χ 1 = g := if_pos o
    have χ0 : χ 0 = f := if_neg z
    obtain ⟨ps, fs, h1, h2, h3, h4, h5, h6⟩ := span_play F S χ (fun t t0 t1 => by
      show At _ (if 0 < t then g else f)
      split
      · next h => exact (at' t t0 t1).1 h
      · next h => exact (at' t t0 t1).2 h) (fun s t => by
      show Near (if 0 < s then g else f) (if 0 < t then g else f)
      split <;> split
      · exact .refl _
      · exact n.symm
      · exact n
      · exact .refl _) (bent_height d (corner f).m (corner g).m) (le_refl _) (le_refl _)
    have b0 : blend (corner (R := R) f).m (corner g).m 0 = (corner f).m := by
      unfold blend
      ext <;> simp only <;> ring
    have b1 : blend (corner (R := R) f).m (corner g).m 1 = (corner g).m := by
      unfold blend
      ext <;> simp only <;> ring
    rw [b0, ← place_same cf.1 sf] at h1 h2 h3 h4
    rw [b1, ← place_same cg.1 sg] at h2
    rw [χ0] at h4 h5 h6
    rw [χ1] at h5 h6
    refine ⟨ps, fs, h1, h2, ?_, h4, h5, h6⟩
    rw [h3, two]
    lin
  have d10 : dist (1 : R) 0 = 1 := (max2_left (by lin)).trans (by ring)
  have d01 : dist (0 : R) 1 = 1 := (max2_right (by lin)).trans (by ring)
  have d00 : dist (0 : R) 0 = 0 := (max2_right (by lin)).trans (by ring)
  have sub := near_cases hf hg n ne
  rcases corner_cases (R := R) hf with ⟨kf, ef⟩ | ⟨kf, ef⟩ | ⟨kf, ef⟩ <;>
    rcases corner_cases (R := R) hg with ⟨kg, eg⟩ | ⟨kg, eg⟩ | ⟨kg, eg⟩
  · exact absurd sub (by rw [kf.2, kg.2]; omega)
  · have fg : f ⊆ g := sub.elim (·.1) fun h => absurd h.2 (by rw [kf.2, kg.2]; decide)
    refine main f g [] ⟨rfl, fun _ => rfl, ?_, ?_⟩ ⟨rfl, ?_, fun _ => rfl, ?_⟩ ?_ ?_ ?_
    all_goals (try rw [ef]) <;> (try rw [eg])
    · exact fun h => absurd h z
    · exact fun h => absurd h z
    · exact fun h => absurd h z
    · exact fun h => absurd h z
    · exact ⟨ef ▸ cf.1, eg ▸ cg.1, fun _ => kf, fun _ => kg, fun h => absurd h (by simp [z]),
        fun _ _ => fg, fun _ h => absurd h (by simp [z]), fun _ h => absurd h (by simp [z])⟩
    · show dist (1 : R) 0 + dist (0 : R) 1 + dist (0 : R) 0 = 2
      rw [d10, d01, d00]; ring
    · intro t t0 t1
      constructor
      · exact fun h => .inr (.inl ⟨by show 0 < (1 - t) * 0 + t * 1; lin, rfl⟩)
      · intro h
        have h := not_lt h
        exact .inl ⟨by show 0 < (1 - t) * 1 + t * 0; lin, rfl⟩
  all_goals sorry

end Back

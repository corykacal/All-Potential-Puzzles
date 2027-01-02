-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import FMc
namespace FourMovers
open FourSelectors
variable {R : Type} [Num R]

/-! ## Generic directions exist for every complex -/

section Directions

/-- The value of a polynomial in one variable, lowest coefficient first. -/
def ev : List R → R → R
  | [], _ => 0
  | c :: cs, t => c + t * ev cs t

def addL : List R → List R → List R
  | [], q => q
  | a :: p, q => match q with
    | [] => a :: p
    | b :: q => (a + b) :: addL p q

theorem ev_add (t : R) : ∀ p q : List R, ev (addL p q) t = ev p t + ev q t
  | [], q => by
    show ev q t = 0 + ev q t
    rw [zero_add]
  | a :: p, [] => by
    show ev (a :: p) t = ev (a :: p) t + 0
    rw [add_zero]
  | a :: p, b :: q => by
    show a + b + t * ev (addL p q) t = a + t * ev p t + (b + t * ev q t)
    rw [ev_add t p q]
    ring

theorem ev_scale (c t : R) : ∀ p : List R, ev (p.map (c * ·)) t = c * ev p t
  | [] => (mul_zero c).symm
  | a :: p => by
    show c * a + t * ev (p.map (c * ·)) t = c * (a + t * ev p t)
    rw [ev_scale c t p]
    ring

def mulL : List R → List R → List R
  | [], _ => []
  | a :: p, q => addL (q.map (a * ·)) (0 :: mulL p q)

theorem ev_mul (t : R) : ∀ p q : List R, ev (mulL p q) t = ev p t * ev q t
  | [], q => (zero_mul _).symm
  | a :: p, q => by
    show ev (addL (q.map (a * ·)) (0 :: mulL p q)) t = (a + t * ev p t) * ev q t
    rw [ev_add, ev_scale]
    show a * ev q t + (0 + t * ev (mulL p q) t) = _
    rw [ev_mul t p q]
    ring

/-- The quotient by the factor `t - r`. -/
def quo (r : R) : List R → List R
  | [] => []
  | _ :: cs => addL cs ((quo r cs).map (r * ·))

theorem quo_eq (r t : R) : ∀ cs, ev cs t - ev cs r = (t - r) * ev (quo r cs) t
  | [] => by
    show (0:R) - 0 = (t - r) * 0
    ring
  | c :: cs => by
    show c + t * ev cs t - (c + r * ev cs r) = (t - r) * ev (addL cs ((quo r cs).map (r * ·))) t
    rw [ev_add, ev_scale]
    lin [mulEQ (quo_eq r t cs) r]

theorem addL_len : ∀ p q : List R, ∀ n, p.length ≤ n → q.length ≤ n → (addL p q).length ≤ n
  | [], _, _, _, h => h
  | _ :: _, [], _, h, _ => h
  | _ :: p, _ :: q, n, h, g => by
    cases n with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ n => exact Nat.succ_le_succ (addL_len p q n (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ g))

theorem quo_len (r : R) : ∀ cs n, cs.length ≤ n + 1 → (quo r cs).length ≤ n
  | [], _, _ => Nat.zero_le _
  | _ :: cs, n, h => by
    refine addL_len _ _ _ (Nat.le_of_succ_le_succ h) ?_
    rw [List.length_map]
    cases n with
    | zero =>
      have : cs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (Nat.le_of_succ_le_succ h))
      rw [this]
      exact Nat.le_refl _
    | succ n => exact Nat.le_succ_of_le (quo_len r cs n (Nat.le_of_succ_le_succ h))

/-- A polynomial that is not zero everywhere has finitely many roots. -/
theorem roots : ∀ (n : Nat) (cs : List R), cs.length ≤ n → (∃ t, ev cs t ≠ 0) →
    ∃ l : List R, ∀ t, ev cs t = 0 → t ∈ l
  | 0, cs, h, ⟨t, g⟩ => by
    have : cs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    rw [this] at g
    exact absurd rfl g
  | n + 1, cs, h, ⟨t, g⟩ => by
    rcases Classical.em (∃ r, ev cs r = 0) with ⟨r, hr⟩ | no
    · have e : ∀ t, ev cs t = (t - r) * ev (quo r cs) t := fun t => by
        have := quo_eq r t cs
        rw [hr] at this
        lin
      obtain ⟨l, hl⟩ := roots n (quo r cs) (quo_len r cs n h) ⟨t, fun z => g (by rw [e, z, mul_zero])⟩
      refine ⟨r :: l, fun t ht => ?_⟩
      rw [e] at ht
      rcases mul_eq_zero ht with k | k
      · have : t = r := by lin
        rw [this]
        exact List.mem_cons_self _ _
      · exact List.mem_cons_of_mem _ (hl t k)
    · exact ⟨[], fun t ht => absurd ⟨t, ht⟩ no⟩

/-- The point at the share `t` of the way from `u` to `p`, for every face. -/
def mix (u p : Face → Vec R) (t : R) : Face → Vec R := fun f =>
  ⟨(u f).x + t * ((p f).x - (u f).x), (u f).y + t * ((p f).y - (u f).y), (u f).z + t * ((p f).z - (u f).z)⟩

theorem mix_zero (u p : Face → Vec R) : mix u p 0 = u := by
  funext f
  unfold mix
  ext <;> simp only <;> ring

theorem mix_one (u p : Face → Vec R) : mix u p 1 = p := by
  funext f
  unfold mix
  ext <;> simp only <;> ring

/-- A function of the directions that is a polynomial along every line. -/
def Poly (g : (Face → Vec R) → R) : Prop := ∀ u p, ∃ cs : List R, ∀ t, g (mix u p t) = ev cs t

theorem Poly.add {g h : (Face → Vec R) → R} (a : Poly g) (b : Poly h) : Poly fun u => g u + h u := by
  intro u p
  obtain ⟨cs, hc⟩ := a u p
  obtain ⟨ds, hd⟩ := b u p
  exact ⟨addL cs ds, fun t => by show g _ + h _ = _; rw [ev_add, hc, hd]⟩

theorem Poly.mul {g h : (Face → Vec R) → R} (a : Poly g) (b : Poly h) : Poly fun u => g u * h u := by
  intro u p
  obtain ⟨cs, hc⟩ := a u p
  obtain ⟨ds, hd⟩ := b u p
  exact ⟨mulL cs ds, fun t => by show g _ * h _ = _; rw [ev_mul, hc, hd]⟩

theorem Poly.sub {g h : (Face → Vec R) → R} (a : Poly g) (b : Poly h) : Poly fun u => g u - h u := by
  intro u p
  obtain ⟨cs, hc⟩ := a u p
  obtain ⟨ds, hd⟩ := b u p
  refine ⟨addL cs (ds.map ((-1) * ·)), fun t => ?_⟩
  show g _ - h _ = _
  rw [ev_add, ev_scale, hc, hd]
  ring

theorem Poly.px (f : Face) : Poly (R := R) fun u => (u f).x := fun u p =>
  ⟨[(u f).x, (p f).x - (u f).x], fun t => by
    show _ + _ = _ + t * (_ + t * 0)
    ring⟩
theorem Poly.py (f : Face) : Poly (R := R) fun u => (u f).y := fun u p =>
  ⟨[(u f).y, (p f).y - (u f).y], fun t => by
    show _ + _ = _ + t * (_ + t * 0)
    ring⟩
theorem Poly.pz (f : Face) : Poly (R := R) fun u => (u f).z := fun u p =>
  ⟨[(u f).z, (p f).z - (u f).z], fun t => by
    show _ + _ = _ + t * (_ + t * 0)
    ring⟩

theorem Poly.det (a b c : Face) : Poly (R := R) fun u => FourMovers.det (u a) (u b) (u c) :=
  (((Poly.px a).mul (((Poly.py b).mul (Poly.pz c)).sub ((Poly.pz b).mul (Poly.py c)))).sub
    ((Poly.py a).mul (((Poly.px b).mul (Poly.pz c)).sub ((Poly.pz b).mul (Poly.px c))))).add
    ((Poly.pz a).mul (((Poly.px b).mul (Poly.py c)).sub ((Poly.py b).mul (Poly.px c))))

/-- The coordinate that belongs to the size of a face equals one. -/
def Slice (K : Complex) (u : Face → Vec R) : Prop :=
  (∀ f, Kind K 1 f → (u f).x = 1) ∧ (∀ f, Kind K 2 f → (u f).y = 1) ∧ (∀ f, Kind K 3 f → (u f).z = 1)

/-- All coordinates are positive and at most one. -/
def Box (K : Complex) (u : Face → Vec R) : Prop := ∀ f ∈ K.faces,
  (0 < (u f).x ∧ 0 < (u f).y ∧ 0 < (u f).z) ∧
  (f.length ≠ 1 → (u f).x < 1) ∧ (f.length ≠ 2 → (u f).y < 1) ∧ (f.length ≠ 3 → (u f).z < 1)

theorem mix_slice {K : Complex} {u p : Face → Vec R} (hu : Slice K u) (hp : Slice K p) (t : R) :
    Slice K (mix u p t) := by
  refine ⟨fun f k => ?_, fun f k => ?_, fun f k => ?_⟩ <;> unfold mix <;> simp only
  · rw [hu.1 f k, hp.1 f k]; ring
  · rw [hu.2.1 f k, hp.2.1 f k]; ring
  · rw [hu.2.2 f k, hp.2.2 f k]; ring

/-- A statement that holds for all small positive numbers. -/
def Soon (P : R → Prop) : Prop := ∃ e : R, 0 < e ∧ ∀ t, 0 < t → t < e → P t

theorem Soon.and {P Q : R → Prop} (h : Soon P) (g : Soon Q) : Soon fun t => P t ∧ Q t := by
  obtain ⟨a, a0, ha⟩ := h
  obtain ⟨b, b0, hb⟩ := g
  rcases Num.le_total' a b with k | k
  · exact ⟨a, a0, fun t t0 h => ⟨ha t t0 h, hb t t0 (lt_of_lt_of_le h k)⟩⟩
  · exact ⟨b, b0, fun t t0 h => ⟨ha t t0 (lt_of_lt_of_le h k), hb t t0 h⟩⟩

theorem Soon.all {A : Type} {P : A → R → Prop} : ∀ L : List A, (∀ a ∈ L, Soon (P a)) →
    Soon fun t => ∀ a ∈ L, P a t
  | [], _ => ⟨1, one_pos, fun _ _ _ _ h => absurd h (List.not_mem_nil _)⟩
  | a :: L, h => by
    obtain ⟨e, e0, he⟩ := (h a (List.mem_cons_self _ _)).and
      (Soon.all L fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨e, e0, fun t t0 ht b hb => ?_⟩
    rcases List.mem_cons.mp hb with k | k
    · rw [k]; exact (he t t0 ht).1
    · exact (he t t0 ht).2 b k

theorem Soon.pos {a : R} (b : R) (h : 0 < a) : Soon fun t => 0 < a + t * b := by
  rcases Num.le_total' 0 b with g | g
  · refine ⟨1, one_pos, fun t t0 _ => ?_⟩
    have := mul_nonneg (le_of_lt t0) g
    show 0 < a + t * b
    lin
  · have p : 0 < 1 - b := by lin [one_pos (R := R)]
    have q := rec_pos p
    have e := mul_rec (ne_of_pos p)
    refine ⟨a * rec' (1 - b), mul_pos h q, fun t t0 ht => ?_⟩
    have := mul_lt_left p ht
    have k : (1 - b) * (a * rec' (1 - b)) = a := by lin [mulEQ e a]
    rw [k] at this
    show 0 < a + t * b
    lin

theorem Soon.lt {a : R} (b : R) (h : a < 1) : Soon fun t => a + t * (b - a) < 1 := by
  obtain ⟨e, e0, he⟩ := Soon.pos (a := 1 - a) (a - b) (pos_sub h)
  exact ⟨e, e0, fun t t0 ht => by
    have := he t t0 ht
    show a + t * (b - a) < 1
    lin⟩

theorem mix_box {K : Complex} {u : Face → Vec R} (p : Face → Vec R) (h : Box K u) :
    Soon fun t => Box K (mix u p t) := by
  refine Soon.all K.faces fun f hf => ?_
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h f hf
  have orr : ∀ {A : Prop} {P : R → Prop}, (A → Soon P) → Soon fun t => A → P t := by
    intro A P g
    rcases Classical.em A with k | k
    · obtain ⟨e, e0, he⟩ := g k
      exact ⟨e, e0, fun t t0 ht _ => he t t0 ht⟩
    · exact ⟨1, one_pos, fun _ _ _ a => absurd a k⟩
  exact ((Soon.pos _ h1).and ((Soon.pos _ h2).and (Soon.pos _ h3))).and
    ((orr fun k => Soon.lt _ (h4 k)).and ((orr fun k => Soon.lt _ (h5 k)).and
      (orr fun k => Soon.lt _ (h6 k))))

/-- A demand on the directions that can be met alone. -/
def Mild (K : Complex) (g : (Face → Vec R) → R) : Prop :=
  Poly g ∧ ∃ p, Slice K p ∧ g p ≠ 0

/-- Finitely many demands that can be met one at a time can be met together in the box. -/
theorem together {K : Complex} {u : Face → Vec R} (hs : Slice K u) (hb : Box K u) :
    ∀ L : List ((Face → Vec R) → R), (∀ g ∈ L, Mild K g) →
      ∃ u : Face → Vec R, Slice K u ∧ Box K u ∧ ∀ g ∈ L, g u ≠ 0
  | [], _ => ⟨u, hs, hb, fun _ h => absurd h (List.not_mem_nil _)⟩
  | g :: L, h => by
    obtain ⟨u, us, ub, ul⟩ := together hs hb L fun g hg => h g (List.mem_cons_of_mem _ hg)
    obtain ⟨_, p, ps, pg⟩ := h g (List.mem_cons_self _ _)
    have bad : ∀ M : List ((Face → Vec R) → R), (∀ f ∈ M, f ∈ g :: L) →
        ∃ l : List R, ∀ f ∈ M, ∀ t, f (mix u p t) = 0 → t ∈ l := by
      intro M
      induction M with
      | nil => exact fun _ => ⟨[], fun _ h => absurd h (List.not_mem_nil _)⟩
      | cons f M ih =>
        intro hM
        obtain ⟨l, hl⟩ := ih fun f hf => hM f (List.mem_cons_of_mem _ hf)
        have hf := hM f (List.mem_cons_self _ _)
        obtain ⟨cs, hc⟩ := (h f hf).1 u p
        have nz : ∃ t, ev cs t ≠ 0 := by
          rcases List.mem_cons.mp hf with e | e
          · exact ⟨1, by rw [← hc, mix_one, e]; exact pg⟩
          · exact ⟨0, by rw [← hc, mix_zero]; exact ul f e⟩
        obtain ⟨l', hl'⟩ := roots _ cs (Nat.le_refl _) nz
        refine ⟨l' ++ l, fun f' hf' t ht => ?_⟩
        rcases List.mem_cons.mp hf' with e | e
        · rw [e, hc] at ht
          exact List.mem_append_left _ (hl' t ht)
        · exact List.mem_append_right _ (hl f' e t ht)
    obtain ⟨l, hl⟩ := bad (g :: L) fun _ h => h
    obtain ⟨e, e0, he⟩ := mix_box p ub
    obtain ⟨t, t0, te, tl⟩ := dodge l e0
    exact ⟨mix u p t, mix_slice us ps t, he t t0 te, fun f hf z => tl (hl f hf t z)⟩

/-! ### A curve on which three points are dependent only if their numbers add up to zero -/

/-- The direction with the number `x`, scaled so that the coordinate of its size is one. -/
noncomputable def curve (x : Face → R) (f : Face) : Vec R :=
  if f.length = 1 then ⟨1, x f, x f * (x f * x f)⟩
  else if f.length = 2 then ⟨rec' (x f), 1, x f * x f⟩
  else ⟨rec' (x f * (x f * x f)), rec' (x f * x f), 1⟩

theorem curve_slice (K : Complex) (x : Face → R) : Slice K (curve x) := by
  refine ⟨fun f k => ?_, fun f k => ?_, fun f k => ?_⟩ <;> unfold curve <;> rw [k.2] <;> rfl

theorem curve_form (x : Face → R) (f : Face) (h : x f ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ (curve x f).x = c ∧ (curve x f).y = c * x f ∧
      (curve x f).z = c * (x f * (x f * x f)) := by
  have ne : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun h g k => (mul_eq_zero k).elim h g
  have rne : ∀ {a : R}, a ≠ 0 → rec' a ≠ 0 := by
    intro a h k
    have := mul_rec h
    rw [k, mul_zero] at this
    exact ne_of_lt one_pos this
  unfold curve
  split
  · exact ⟨1, ne_of_pos one_pos, rfl, (one_mul _).symm, (one_mul _).symm⟩
  split
  · have e := mul_rec h
    refine ⟨rec' (x f), rne h, rfl, ?_, ?_⟩
    · show (1 : R) = rec' (x f) * x f
      lin
    · show x f * x f = rec' (x f) * (x f * (x f * x f))
      lin [mulEQ e (x f * x f)]
  · have h2 := ne h h
    have h3 := ne h h2
    have e2 := mul_rec h2
    have e3 := mul_rec h3
    refine ⟨rec' (x f * (x f * x f)), rne h3, rfl, ?_, by
      show (1 : R) = rec' (x f * (x f * x f)) * (x f * (x f * x f))
      lin⟩
    show rec' (x f * x f) = _
    refine mul_cancel h2 ?_
    rw [e2]
    lin

theorem curve_det (x : Face → R) {f g h : Face} (hf : x f ≠ 0) (hg : x g ≠ 0) (hh : x h ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ det (curve x f) (curve x g) (curve x h) =
      c * ((x g - x f) * ((x h - x f) * ((x h - x g) * (x f + x g + x h)))) := by
  have ne : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun h g k => (mul_eq_zero k).elim h g
  obtain ⟨a, a0, ax, ay, az⟩ := curve_form x f hf
  obtain ⟨b, b0, bx, by', bz⟩ := curve_form x g hg
  obtain ⟨c, c0, cx, cy, cz⟩ := curve_form x h hh
  refine ⟨a * (b * c), ne a0 (ne b0 c0), ?_⟩
  unfold det
  rw [ax, ay, az, bx, by', bz, cx, cy, cz]
  ring

/-- The faces can be numbered without repetition. -/
theorem numbering (L : List Face) : ∃ N : Face → Nat, ∀ a ∈ L, ∀ b ∈ L, N a = N b → a = b := by
  induction L with
  | nil => exact ⟨fun _ => 0, fun _ h => absurd h (List.not_mem_nil _)⟩
  | cons x L ih =>
    obtain ⟨N, h⟩ := ih
    refine ⟨fun a => if a = x then 0 else N a + 1, fun a ha b hb e => ?_⟩
    rcases Classical.em (a = x) with g | g <;> rcases Classical.em (b = x) with k | k
    · rw [g, k]
    · simp only [g, k, if_true, if_false] at e
      exact absurd e (by omega)
    · simp only [g, k, if_true, if_false] at e
      exact absurd e (by omega)
    · simp only [g, k, if_false] at e
      exact h a ((List.mem_cons.mp ha).resolve_left g) b ((List.mem_cons.mp hb).resolve_left k) (by omega)

theorem nat_inj {m n : Nat} (h : (nat m : R) = nat n) : m = n := by
  have up : ∀ a b : Nat, a < b → (nat a : R) < nat b := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have e : (nat (a + k + 1) : R) = nat a + nat (k + 1) := by rw [Nat.add_assoc, nat_add]
    rw [e]
    have := nat_pos (R := R) k
    lin
  rcases Nat.lt_trichotomy m n with g | g | g
  · exact absurd h (ne_of_lt (up _ _ g))
  · exact g
  · exact absurd h.symm (ne_of_lt (up _ _ g))

/-- All numbers positive: no three directions are dependent and no two are parallel. -/
theorem plain_curve (K : Complex) : ∃ p : Face → Vec R, Slice K p ∧
    (∀ a ∈ K.faces, ∀ b ∈ K.faces, a ≠ b → (p a).x * (p b).y - (p a).y * (p b).x ≠ 0) ∧
    ∀ a ∈ K.faces, ∀ b ∈ K.faces, ∀ c ∈ K.faces, a ≠ b → a ≠ c → b ≠ c → det (p a) (p b) (p c) ≠ 0 := by
  have ne : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun h g k => (mul_eq_zero k).elim h g
  obtain ⟨N, hN⟩ := numbering K.faces
  let x : Face → R := fun f => nat (N f + 1)
  have x0 : ∀ f, 0 < x f := fun f => nat_pos _
  have xi : ∀ a ∈ K.faces, ∀ b ∈ K.faces, a ≠ b → x b - x a ≠ 0 := by
    intro a ha b hb h e
    have : (nat (N a + 1) : R) = nat (N b + 1) := by
      have e : (nat (N b + 1) : R) - nat (N a + 1) = 0 := e
      lin
    exact h (hN a ha b hb (by have := nat_inj this; omega))
  refine ⟨curve x, curve_slice K x, ?_, ?_⟩
  · intro a ha b hb h
    obtain ⟨c, c0, cx, cy, _⟩ := curve_form x a (ne_of_pos (x0 a))
    obtain ⟨e, e0, ex, ey, _⟩ := curve_form x b (ne_of_pos (x0 b))
    rw [cx, cy, ex, ey, show c * (e * x b) - c * x a * e = c * (e * (x b - x a)) by ring]
    exact ne c0 (ne e0 (xi a ha b hb h))
  · intro a ha b hb c hc h1 h2 h3
    obtain ⟨k, k0, e⟩ := curve_det x (ne_of_pos (x0 a)) (ne_of_pos (x0 b)) (ne_of_pos (x0 c))
    rw [e]
    refine ne k0 (ne (xi a ha b hb h1) (ne (xi a ha c hc h2) (ne (xi b hb c hc h3) (ne_of_pos ?_))))
    lin [x0 a, x0 b, x0 c]

/-- One chosen triple can be made dependent while all other triples stay independent. -/
theorem bent_curve (K : Complex) {v a b : Face} (va : v ≠ a) (vb : v ≠ b) (ab : a ≠ b) :
    ∃ p : Face → Vec R, Slice K p ∧ det (p v) (p a) (p b) = 0 ∧
    ∀ f ∈ K.faces, ∀ g ∈ K.faces, ∀ h ∈ K.faces, f ≠ g → f ≠ h → g ≠ h →
      (¬ (f = v ∨ f = a ∨ f = b) ∨ ¬ (g = v ∨ g = a ∨ g = b) ∨ ¬ (h = v ∨ h = a ∨ h = b)) →
      det (p f) (p g) (p h) ≠ 0 := by
  have ne : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := fun h g k => (mul_eq_zero k).elim h g
  have o := one_pos (R := R)
  obtain ⟨N, hN⟩ := numbering K.faces
  let x : Face → R := fun f => if f = v then 1 else if f = a then 2 else if f = b then -3
    else nat (N f) + 4
  have xv : x v = 1 := if_pos rfl
  have xa : x a = 2 := (if_neg (Ne.symm va)).trans (if_pos rfl)
  have xb : x b = -3 := (if_neg (Ne.symm vb)).trans ((if_neg (Ne.symm ab)).trans (if_pos rfl))
  have xo : ∀ f, ¬ (f = v ∨ f = a ∨ f = b) → x f = nat (N f) + 4 := fun f h =>
    (if_neg fun e => h (.inl e)).trans ((if_neg fun e => h (.inr (.inl e))).trans
      (if_neg fun e => h (.inr (.inr e))))
  have xo4 : ∀ f, ¬ (f = v ∨ f = a ∨ f = b) → 4 ≤ x f := fun f h => by
    rw [xo f h]
    lin [nat_nonneg (R := R) (N f)]
  have xnb : ∀ f, f ≠ b → 1 ≤ x f := by
    intro f h
    rcases Classical.em (f = v ∨ f = a ∨ f = b) with (e | e | e) | e
    · rw [e, xv]; exact le_refl _
    · rw [e, xa]; lin
    · exact absurd e h
    · lin [xo4 f e]
  have xall : ∀ f, -3 ≤ x f := by
    intro f
    rcases Classical.em (f = b) with e | e
    · rw [e, xb]; exact le_refl _
    · lin [xnb f e]
  have x0 : ∀ f, x f ≠ 0 := by
    intro f
    rcases Classical.em (f = b) with e | e
    · rw [e, xb]; intro k; lin
    · intro k; lin [xnb f e]
  have xi : ∀ f ∈ K.faces, ∀ g ∈ K.faces, f ≠ g → x g - x f ≠ 0 := by
    intro f hf g hg h e
    rcases Classical.em (f = v ∨ f = a ∨ f = b) with k | k <;>
      rcases Classical.em (g = v ∨ g = a ∨ g = b) with l | l
    · rcases k with rfl | rfl | rfl <;> rcases l with rfl | rfl | rfl <;>
        first
        | exact absurd rfl h
        | (rw [xv, xa] at e; lin)
        | (rw [xv, xb] at e; lin)
        | (rw [xa, xb] at e; lin)
    · have := xo4 g l
      rcases k with rfl | rfl | rfl
      · rw [xv] at e; lin
      · rw [xa] at e; lin
      · rw [xb] at e; lin
    · have := xo4 f k
      rcases l with rfl | rfl | rfl
      · rw [xv] at e; lin
      · rw [xa] at e; lin
      · rw [xb] at e; lin
    · rw [xo f k, xo g l] at e
      exact h (hN f hf g hg (nat_inj (R := R) (by lin)))
  refine ⟨curve x, curve_slice K x, ?_, ?_⟩
  · obtain ⟨k, _, e⟩ := curve_det x (x0 v) (x0 a) (x0 b)
    rw [e, xv, xa, xb]
    ring
  · intro f hf g hg h hh fg fh gh out
    obtain ⟨k, k0, e⟩ := curve_det x (x0 f) (x0 g) (x0 h)
    rw [e]
    refine ne k0 (ne (xi f hf g hg fg) (ne (xi f hf h hh fh) (ne (xi g hg h hh gh) (ne_of_pos ?_))))
    have duo : ∀ s t : Face, s ≠ t → -2 ≤ x s + x t := by
      intro s t st
      rcases Classical.em (s = b) with e | e
      · have := xnb t fun k => st (by rw [e, k])
        lin [xall s]
      · lin [xnb s e, xall t]
    rcases out with k | k | k
    · lin [xo4 f k, duo g h gh]
    · lin [xo4 g k, duo f h fh]
    · lin [xo4 h k, duo f g fg]

end Directions
end FourMovers
